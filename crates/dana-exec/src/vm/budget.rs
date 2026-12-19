#![forbid(unsafe_code)]

use crate::runtime::fault::{FaultDecision, FaultKind, check_fault, record_event};
use crate::vm::batch::{ColumnBatch, ColumnData};
use crate::vm::stream::VmError;
use dana_core::ir::{Base, Payload, ScalarTy, Value};
use std::cell::Cell;
use std::ops::Deref;
use std::rc::Rc;

pub const DEFAULT_MAX_MEMORY_MB: usize = 512;
pub const DEFAULT_MAX_MEMORY_BYTES: usize = DEFAULT_MAX_MEMORY_MB * 1024 * 1024;

const _: () = {
    assert!(DEFAULT_MAX_MEMORY_MB >= 1);
    assert!(DEFAULT_MAX_MEMORY_BYTES == DEFAULT_MAX_MEMORY_MB * 1024 * 1024);
};

#[derive(Clone, Debug)]
pub struct VmMemoryBudget {
    used: Rc<Cell<usize>>,
    limit_bytes: usize,
}

impl Default for VmMemoryBudget {
    fn default() -> Self {
        Self::new(DEFAULT_MAX_MEMORY_BYTES)
    }
}

impl VmMemoryBudget {
    #[must_use]
    pub fn new(limit_bytes: usize) -> Self {
        Self {
            used: Rc::new(Cell::new(0)),
            limit_bytes: limit_bytes.max(1),
        }
    }

    pub fn from_mb(mb: usize) -> Result<Self, String> {
        if mb == 0 {
            return Err("max memory limit must be at least 1 MiB".into());
        }
        let bytes = mb
            .checked_mul(1024 * 1024)
            .ok_or_else(|| "max memory limit overflows address space".to_owned())?;
        Ok(Self::new(bytes))
    }

    #[must_use]
    pub fn used_bytes(&self) -> usize {
        self.used.get()
    }

    #[must_use]
    pub fn limit_bytes(&self) -> usize {
        self.limit_bytes
    }

    pub fn try_reserve(&self, bytes: usize) -> Result<(), VmError> {
        if bytes == 0 {
            return Ok(());
        }
        if let FaultDecision::Fail(msg) = check_fault(FaultKind::MemoryReserve) {
            record_event("memory_cap_hit");
            return Err(VmError::Host(format!("memory limit exceeded ({msg})")));
        }
        let cur = self.used.get();
        let Some(next) = cur.checked_add(bytes) else {
            record_event("memory_cap_hit");
            return Err(VmError::Host(format!(
                "memory limit exceeded (overflow requesting {bytes} bytes against {} byte cap)",
                self.limit_bytes
            )));
        };
        if next > self.limit_bytes {
            record_event("memory_cap_hit");
            return Err(VmError::Host(format!(
                "memory limit exceeded ({next} bytes > {} byte cap)",
                self.limit_bytes
            )));
        }
        self.used.set(next);
        assert!(self.used.get() <= self.limit_bytes);
        Ok(())
    }

    pub fn release(&self, bytes: usize) {
        if bytes == 0 {
            return;
        }
        let cur = self.used.get();
        self.used.set(cur.saturating_sub(bytes));
        assert!(self.used.get() <= self.limit_bytes);
    }

    #[must_use]
    pub fn reservation(&self) -> MemoryReservation {
        MemoryReservation {
            budget: self.clone(),
            reserved: 0,
        }
    }
}

#[derive(Debug)]
pub struct MemoryReservation {
    budget: VmMemoryBudget,
    reserved: usize,
}

impl MemoryReservation {
    pub fn reserve(&mut self, bytes: usize) -> Result<(), VmError> {
        self.budget.try_reserve(bytes)?;
        self.reserved = self.reserved.saturating_add(bytes);
        assert!(self.reserved <= self.budget.used_bytes());
        Ok(())
    }

    pub fn release(&mut self, bytes: usize) {
        let drop_bytes = bytes.min(self.reserved);
        self.reserved -= drop_bytes;
        self.budget.release(drop_bytes);
    }

    pub fn clear(&mut self) {
        let drop_bytes = self.reserved;
        self.reserved = 0;
        self.budget.release(drop_bytes);
    }

    #[must_use]
    pub fn reserved_bytes(&self) -> usize {
        self.reserved
    }

    #[must_use]
    pub fn budget(&self) -> &VmMemoryBudget {
        &self.budget
    }

    pub fn absorb(&mut self, mut other: Self) -> Result<(), VmError> {
        if Rc::ptr_eq(&self.budget.used, &other.budget.used) {
            self.reserved = self.reserved.saturating_add(other.reserved);
            other.reserved = 0;
            Ok(())
        } else {
            let bytes = other.reserved;
            self.reserve(bytes)?;
            other.clear();
            Ok(())
        }
    }
}

impl Drop for MemoryReservation {
    fn drop(&mut self) {
        self.clear();
    }
}

pub struct GuardedBatches {
    batches: Vec<ColumnBatch>,
    _mem: MemoryReservation,
}

impl GuardedBatches {
    #[must_use]
    pub fn new(batches: Vec<ColumnBatch>, mem: MemoryReservation) -> Self {
        Self { batches, _mem: mem }
    }

    #[must_use]
    pub fn unguarded(batches: Vec<ColumnBatch>) -> Self {
        Self {
            batches,
            _mem: VmMemoryBudget::default().reservation(),
        }
    }
}

impl Deref for GuardedBatches {
    type Target = Vec<ColumnBatch>;

    fn deref(&self) -> &Self::Target {
        &self.batches
    }
}

#[derive(Clone, Copy)]
pub struct BatchLimits<'a> {
    pub batch_size: usize,
    pub budget: &'a VmMemoryBudget,
}

impl<'a> BatchLimits<'a> {
    #[must_use]
    pub const fn new(batch_size: usize, budget: &'a VmMemoryBudget) -> Self {
        Self { batch_size, budget }
    }
}

#[must_use]
pub fn payload_bytes(p: &Payload) -> usize {
    let base = std::mem::size_of::<Payload>();
    match p {
        Payload::Text(s) => base + s.len(),
        Payload::Bytes(b) => base + b.len(),
        _ => base,
    }
}

#[must_use]
pub fn batch_bytes(batch: &ColumnBatch) -> usize {
    let mut total = std::mem::size_of::<ColumnBatch>();
    for col in &batch.cols {
        total += std::mem::size_of_val(col);
        total += match &col.data {
            ColumnData::Int(v) | ColumnData::Timestamp(v) | ColumnData::Duration(v) => v.len() * 8,
            ColumnData::Decimal(v) => v.len() * 16,
            ColumnData::Float(v) => v.len() * 8,
            ColumnData::Bool(v) => v.len(),
            ColumnData::Text { offsets, data } | ColumnData::Bytes { offsets, data } => {
                offsets.len() * std::mem::size_of::<usize>() + data.len()
            }
            ColumnData::Date(v) => v.len() * 4,
        };
        if let Some(bm) = &col.validity {
            total += bm.len().div_ceil(64) * 8;
        }
    }
    total
}

#[must_use]
pub fn batches_bytes(batches: &[ColumnBatch]) -> usize {
    batches.iter().map(batch_bytes).sum()
}

#[must_use]
pub fn expanded_batches_rows_bytes(batches: &[ColumnBatch]) -> Option<usize> {
    let row_hdr = std::mem::size_of::<Vec<Value>>();
    let val_sz = std::mem::size_of::<Value>();
    let mut total = 0usize;
    for batch in batches {
        let per_row = batch.cols.len().checked_mul(val_sz)?.checked_add(row_hdr)?;
        let fixed = batch.len.checked_mul(per_row)?;
        total = total.checked_add(fixed)?;
        for col in &batch.cols {
            let heap = match &col.data {
                ColumnData::Text { data, .. } | ColumnData::Bytes { data, .. } => data.len(),
                _ => 0,
            };
            total = total.checked_add(heap)?;
        }
    }
    Some(total)
}

#[must_use]
pub fn value_row_bytes(row: &[Value]) -> usize {
    std::mem::size_of::<Vec<Value>>()
        + std::mem::size_of_val(row)
        + row
            .iter()
            .map(|v| match &v.1 {
                Payload::Text(s) => s.len(),
                Payload::Bytes(b) => b.len(),
                _ => 0,
            })
            .sum::<usize>()
}

fn slot_bytes(ty: ScalarTy) -> usize {
    let base = match ty.base {
        Base::Int | Base::Float | Base::Timestamp | Base::Duration => 8,
        Base::Decimal => 16,
        Base::Date => 4,
        Base::Bool => 1,
        Base::Text | Base::Bytes => std::mem::size_of::<usize>(),
    };
    base + usize::from(ty.nullable)
}

#[must_use]
pub fn payloads_row_bytes(row: &[Payload], tys: &[ScalarTy]) -> usize {
    row.iter()
        .zip(tys)
        .map(|(p, &ty)| {
            let extra = match p {
                Payload::Text(s) => s.len(),
                Payload::Bytes(b) => b.len(),
                _ => 0,
            };
            slot_bytes(ty).saturating_add(extra)
        })
        .sum::<usize>()
        .max(1)
}

#[must_use]
pub fn batch_row_bytes(batch: &ColumnBatch, row: usize) -> usize {
    batch
        .cols
        .iter()
        .map(|col| {
            let extra = if col.is_valid(row) {
                match &col.data {
                    ColumnData::Text { .. } => col.data.text_at(row).map_or(0, str::len),
                    ColumnData::Bytes { .. } => col.data.bytes_at(row).map_or(0, <[u8]>::len),
                    _ => 0,
                }
            } else {
                0
            };
            slot_bytes(col.ty).saturating_add(extra)
        })
        .sum::<usize>()
        .max(1)
}

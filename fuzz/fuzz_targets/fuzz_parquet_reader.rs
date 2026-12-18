#![no_main]

use dana_core::ir::{
    Adapter, Base, ColGrain, Column, ExtraColumns, Field, Gen, Grain, Label, Risk, ScalarTy,
    Source, SourceTy, TableTy, Trust,
};
use dana_exec::formats::StreamSinks;
use dana_exec::formats::csv::stream_csv_source;
use dana_exec::formats::json_io::{stream_json_array_source, stream_jsonl_source};
use dana_exec::formats::parquet::reader::{
    parquet_bytes, read_parquet_metadata, stream_parquet_source_budgeted,
};
use dana_exec::vm::budget::VmMemoryBudget;
use libfuzzer_sys::fuzz_target;
use std::io::Cursor;

fn fuzz_source(path: &str) -> Source {
    let untrusted = Label {
        tags: Vec::new(),
        trust: Trust::Untrusted,
    };
    let cols = vec![
        Column {
            name: "id".into(),
            raw: "id".into(),
            ty: ScalarTy::required(Base::Int),
            label: untrusted.clone(),
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
        Column {
            name: "name".into(),
            raw: "name".into(),
            ty: ScalarTy::optional(Base::Text),
            label: untrusted.clone(),
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
        Column {
            name: "amt".into(),
            raw: "amt".into(),
            ty: ScalarTy::optional(Base::Decimal),
            label: untrusted.clone(),
            risk: Risk::Current,
            person: false,
            predicate: None,
        },
    ];
    let fields: Vec<Field> = cols
        .iter()
        .map(|c| Field {
            name: c.name.clone(),
            ty: c.ty,
            label: c.label.clone(),
            grain: ColGrain {
                risk: c.risk,
                origins: Vec::new(),
            },
            generation: Gen::Raw,
        })
        .collect();
    let ty = TableTy {
        fields,
        membership: untrusted.clone(),
        order: untrusted.clone(),
        grain: Grain {
            keys: Vec::new(),
            singleton: false,
        },
        outcome: untrusted,
    };
    Source {
        name: "fuzz".into(),
        ty: SourceTy(
            Adapter::File(path.into(), ExtraColumns::Quarantine),
            ty,
            None,
        ),
        columns: cols,
        keys: Vec::new(),
    }
}

fuzz_target!(|data: &[u8]| {
    if data.len() > 256 * 1024 {
        return;
    }
    let pq_src = fuzz_source("fuzz.parquet");
    let budget = VmMemoryBudget::new(4 * 1024 * 1024);
    let _ = read_parquet_metadata(parquet_bytes(data));
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut |_| Ok(()),
        on_bad: &mut |_| Ok(()),
    };
    let _ = stream_parquet_source_budgeted(
        parquet_bytes(data),
        &pq_src,
        None,
        Some(&budget),
        &mut sinks,
    );
    if data.len() <= 16 * 1024 {
        let csv_src = fuzz_source("fuzz.csv");
        let _ = stream_csv_source(Cursor::new(data), &csv_src, b',', 1024, &mut sinks);
        let jsonl_src = fuzz_source("fuzz.jsonl");
        let _ = stream_jsonl_source(Cursor::new(data), &jsonl_src, 1024, &mut sinks);
        let json_src = fuzz_source("fuzz.json");
        let _ = stream_json_array_source(Cursor::new(data), &json_src, 1024, &mut sinks);
    }
});

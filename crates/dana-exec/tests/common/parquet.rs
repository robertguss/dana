#![forbid(unsafe_code)]

use dana_core::ir::{
    Adapter, Column, ExtraColumns, Field, Grain, Label, Risk, Source, SourceTy, TableTy, Trust,
};
use dana_exec::formats::StreamSinks;
use dana_exec::formats::parquet::reader::stream_parquet_source;
use dana_exec::vm::batch::ColumnBatch;
use parquet::file::reader::ChunkReader;

pub fn read_parquet_fields<R: ChunkReader + 'static>(
    reader: R,
    fields: &[Field],
) -> Result<Vec<ColumnBatch>, String> {
    let columns: Vec<Column> = fields
        .iter()
        .map(|f| Column {
            name: f.name.clone(),
            raw: f.name.clone(),
            ty: f.ty,
            label: f.label.clone(),
            risk: Risk::Current,
            person: false,
            predicate: None,
        })
        .collect();
    let table_ty = TableTy {
        fields: fields.to_vec(),
        grain: Grain {
            keys: vec![],
            singleton: false,
        },
        membership: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        order: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
        outcome: Label {
            tags: vec![],
            trust: Trust::Trusted,
        },
    };
    let source = Source {
        name: "pq".into(),
        ty: SourceTy(
            Adapter::File("pq.parquet".into(), ExtraColumns::Reject),
            table_ty,
            None,
        ),
        columns,
        keys: vec![],
    };
    let mut batches = Vec::new();
    let mut bad_err: Option<String> = None;
    let mut on_ok = |b: ColumnBatch| -> Result<(), String> {
        batches.push(b);
        Ok(())
    };
    let mut on_bad = |_: ColumnBatch| -> Result<(), String> {
        bad_err = Some("invalid scalar payload in Parquet row".to_owned());
        Ok(())
    };
    let mut sinks = StreamSinks {
        collect_ok: true,
        collect_bad: true,
        on_ok: &mut on_ok,
        on_bad: &mut on_bad,
    };
    stream_parquet_source(reader, &source, None, &mut sinks)?;
    if let Some(err) = bad_err {
        return Err(err);
    }
    Ok(batches)
}

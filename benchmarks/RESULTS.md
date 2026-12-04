# Dana v0.7.3 End-to-End & Warm-Engine Benchmarks

Reproducible pipeline benchmarks comparing **Dana v0.7.3 (pre-1.0, Zero-Crate Rust)** against **DuckDB**, **Polars (lazy)**, **Pandas (vectorized NumPy)**, and **Python stdlib / `sqlite3`** across six workloads (including **W5: 10,000,000-row / 1+ GB CSV and Zstd Parquet**).

## Methodology & Environment

- **CPU:** AMD EPYC 9554P 64-Core Processor (8 logical cores)
- **Memory:** 31.3 GiB
- **OS:** Linux 6.12.115 (x86_64)
- **Toolchain:** `rustc 1.100.0 (0ef1bc386 2026-11-09)` (`target/release/dana`, zero external Rust crates)
- **Baselines:** DuckDB `2.0.1` (standalone `duckdb` CLI on PATH: `not installed`), Polars `2.2.0` (lazy `scan_csv`/`scan_parquet`), Pandas `3.1.2` + NumPy `2.5.5` (`np.select`/`np.where`), PyArrow `26.0.1`, Python `3.15.2` (isolated in `/tmp/dana-bench-venv`).
- **Cold Subprocess Protocol:** 1 warmup + 5 timed runs per engine, each in a **fresh child subprocess** timed with `perf_counter` and isolated kernel peak RSS (`/usr/bin/time -f %M`, falling back to `os.wait4`). Captures process startup, imports, compilation, I/O, compute, and output write.
- **Warm In-Process Protocol (`--warm-worker`):** Python libraries (`numpy`, `pandas`, `polars`, `pyarrow`, `duckdb`) are imported **once** before timing 1 warmup + 5 timed executions, isolating pure engine execution time from ~150–300 ms Python interpreter startup.
- **Output Parity:** Every baseline engine is checked cell-for-cell against Dana after execution (exact keys, counts, FERPA suppressions, exact `Decimal` vs. Python `Decimal`, and `< 1e-9` float parity).

### Reproduce

```sh
cargo build --release
python3 benchmarks/run_benchmarks.py
```

## Headline Results A — Cold Subprocess (End-to-End CLI Latency)

| Workload | Rows | Dana v0.7.3 (ms) | DuckDB Cold (ms) | Polars Lazy Cold (ms) | Pandas Cold (ms) | Python stdlib (ms) | Dana vs. DuckDB | Dana vs. Polars |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| W1: CSV + UDF ETL | 500,500 | **309.8** | 320.7 | 258.4 | 1332.9 | 1328.4 | **1.04× faster** | 1.20× slower |
| W2: 500k×50k Join + UDF | 500,000 | **137.3** | 197.5 | 267.8 | 575.7 | 984.3 | **1.44× faster** | **1.95× faster** |
| W3: SQLite + FERPA Privacy | 250,000 | **91.8** | 263.9 | 326.0 | 536.0 | 157.3 | **2.88× faster** | **3.55× faster** |
| W4: Parquet + Stats + HTML | 200,000 | **91.8** | 284.5 | 230.4 | 475.3 | 597.9 | **3.10× faster** | **2.51× faster** |
| W5a: 10M-Row CSV (1.1 GiB) | 10,000,000 | **6291.0** | 1037.3 | 1031.1 | 4091.8 | n/a | 6.06× slower | 6.10× slower |
| W5b: 10M-Row Parquet | 10,000,000 | **1894.0** | 241.0 | 321.0 | 3971.3 | n/a | 7.86× slower | 5.90× slower |

## Headline Results B — Warm In-Process Engine vs. `dana run` CLI

| Workload | Rows | Dana v0.7.3 CLI (ms) | DuckDB Warm (ms) | Polars Lazy Warm (ms) | Pandas Warm (ms) | Dana vs. DuckDB Warm | Dana vs. Polars Warm |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| W1: CSV + UDF ETL | 500,500 | **309.8** | 200.4 | 40.0 | 954.4 | 1.55× slower | 7.75× slower |
| W2: 500k×50k Join + UDF | 500,000 | **137.3** | 49.5 | 52.1 | 118.2 | 2.77× slower | 2.64× slower |
| W3: SQLite + FERPA Privacy | 250,000 | **91.8** | 132.9 | 146.3 | 165.7 | **1.45× faster** | **1.59× faster** |
| W4: Parquet + Stats + HTML | 200,000 | **91.8** | 179.7 | 21.2 | 81.4 | **1.96× faster** | 4.32× slower |
| W5a: 10M-Row CSV (1.1 GiB) | 10,000,000 | **6291.0** | 1131.8 | 519.0 | 3246.8 | 5.56× slower | 12.12× slower |
| W5b: 10M-Row Parquet | 10,000,000 | **1894.0** | 88.3 | 79.4 | 2846.7 | 21.44× slower | 23.86× slower |

## Kernel Peak RSS Comparison (MiB, Lower Is Better)

| Workload | Dana v0.7.3 (MiB) | DuckDB (MiB) | Polars Lazy (MiB) | Pandas (MiB) | Python stdlib (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| W1: CSV + UDF ETL | **76.6** | 144.3 | 185.1 | 323.8 | 22.3 |
| W2: 500k×50k Join + UDF | **80.7** | 101.8 | 161.1 | 252.9 | 36.2 |
| W3: SQLite + FERPA Privacy | **18.1** | 99.2 | 96.0 | 154.0 | 25.5 |
| W4: Parquet + Stats + HTML | **51.5** | 121.7 | 123.6 | 208.8 | 242.0 |
| W5a: 10M-Row CSV (1.1 GiB) | **1676.6** | 581.2 | 926.7 | 4954.4 | n/a |
| W5b: 10M-Row Parquet | **1754.9** | 109.8 | 328.8 | 4672.0 | n/a |

## Dana v0.3.0 -> v0.7.3 Speedup & Peak-RSS Improvement

| Workload | v0.3.0 Median (ms) | v0.7.3 Median (ms) | Latency Speedup | v0.3.0 Peak RSS (MiB) | v0.7.3 Peak RSS (MiB) | Peak-RSS Reduction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| W1: CSV + UDF ETL | 3602.9 | **309.8** | **11.63× faster** | 1325.1 | **76.6** | **17.30× smaller (−94.2%)** |
| W2: 500k×50k Join + UDF | 1504.0 | **137.3** | **10.96× faster** | 781.8 | **80.7** | **9.69× smaller (−89.7%)** |
| W3: SQLite + FERPA Privacy | 127.1 | **91.8** | **1.38× faster** | 29.0 | **18.1** | **1.60× smaller (−37.6%)** |
| W4: Parquet + Stats + HTML | 1110.2 | **91.8** | **12.09× faster** | 350.1 | **51.5** | **6.80× smaller (−85.3%)** |

## W1: 500,000-Row CSV Quarantine + Pure Dana UDF + GroupBy/Sort

`benchmarks/w1_csv_udf_etl.dana`: exact-Decimal UDF, bad-row quarantine, 32-group aggregate, descending sort.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (exact `Decimal`, columnar CSV + inlined UDF) | 309.8 | n/a | 281.8 | 391.2 | 1,615,587 | 76.6 |
| DuckDB (SQL `read_csv` + `CASE` + `GROUP BY`) | 320.7 | 200.4 | 307.3 | 359.3 | 2,497,450 | 144.3 |
| Polars (lazy `scan_csv` + `pl.when` expr) | 258.4 | 40.0 | 243.0 | 276.7 | 12,521,801 | 185.1 |
| Pandas (vectorized `np.select` + `groupby`) | 1332.9 | 954.4 | 1299.0 | 1502.9 | 524,417 | 323.8 |
| Python stdlib (`csv` + `decimal.Decimal`) | 1328.4 | n/a | 1286.7 | 1698.1 | 376,770 | 22.3 |

## W2: 500,000-Row Fact × 50,000-Row Dim Parquet Join + UDF + Agg

`benchmarks/w2_columnar_join_analytics.dana`: Zstd Parquet N:1 checked join, margin UDF, 40-group aggregate.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (columnar Zstd Parquet + checked N:1 join) | 137.3 | n/a | 120.3 | 152.0 | 3,642,474 | 80.7 |
| DuckDB (`read_parquet` SQL join + agg) | 197.5 | 49.5 | 194.2 | 226.6 | 10,102,690 | 101.8 |
| Polars (lazy `scan_parquet` + `join(validate='m:1')`) | 267.8 | 52.1 | 241.4 | 303.3 | 9,598,171 | 161.1 |
| Pandas (`read_parquet` + `np.where` + `merge`) | 575.7 | 118.2 | 572.0 | 621.6 | 4,230,569 | 252.9 |
| Python stdlib (CSV mirror + `dict` join) | 984.3 | n/a | 950.3 | 1036.8 | 507,952 | 36.2 |

## W3: 250,000-Row SQLite Pushdown + `[pii]`/`[ferpa]` Suppression + Rolling Window

`benchmarks/w3_sqlite_pushdown_privacy.dana`: SQLite pushdown, age bucketing, k>=5 distinct-student suppression, 3-term rolling mean.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (vendored SQLite 3.54.1 pushdown + FERPA proof) | 91.8 | n/a | 90.5 | 93.7 | 2,723,486 | 18.1 |
| DuckDB (`LOAD sqlite` + `ATTACH` + SQL window) | 263.9 | 132.9 | 258.7 | 291.6 | 1,881,508 | 99.2 |
| Polars (`read_database` + lazy rolling window) | 326.0 | 146.3 | 315.4 | 340.1 | 1,708,353 | 96.0 |
| Pandas (`read_sql_query` + `pd.cut` + `rolling`) | 536.0 | 165.7 | 512.1 | 566.4 | 1,509,028 | 154.0 |
| Python stdlib (`sqlite3` + Python loop) | 157.3 | n/a | 155.7 | 164.5 | 1,588,955 | 25.5 |

## W4: 200,000-Row Native Zstd Parquet Round-Trip + Stats + Profile + HTML Report

`benchmarks/w4_parquet_stats_report.dana`: Zstd Parquet round-trip, Pearson correlation, OLS regression, profile, SVG/HTML5 report.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (columnar Zstd Parquet + `Stats` + SVG/HTML5) | 91.8 | n/a | 89.0 | 101.5 | 2,178,574 | 51.5 |
| DuckDB (Parquet filter/Zstd copy + `CORR`/`REGR_*` + HTML) | 284.5 | 179.7 | 272.9 | 325.4 | 1,113,214 | 121.7 |
| Polars (lazy `scan_parquet` + `corr`/`cov` + HTML) | 230.4 | 21.2 | 193.1 | 257.3 | 9,419,578 | 123.6 |
| Pandas (`read_parquet`/`to_parquet` + NumPy OLS + HTML) | 475.3 | 81.4 | 471.0 | 517.8 | 2,455,962 | 208.8 |
| Python (`pyarrow` Parquet + Python stats/HTML) | 597.9 | n/a | 586.4 | 686.9 | 334,502 | 242.0 |

## W5a: 10,000,000-Row (1106 MiB) CSV Filter + GroupBy/Sort

`benchmarks/w5_scale_10m_analytics.dana` (`csv` mode): 10M rows, HTTP status filter, 40-group `(region, service)` aggregate, descending sort.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (columnar CSV reader + Arc<[T]> VM) | 6291.0 | n/a | 6117.9 | 6490.7 | 1,589,581 | 1676.6 |
| DuckDB (streaming `read_csv` + SQL agg) | 1037.3 | 1131.8 | 977.3 | 1101.4 | 8,835,572 | 581.2 |
| Polars (lazy streaming `scan_csv`) | 1031.1 | 519.0 | 985.7 | 1185.8 | 19,267,864 | 926.7 |
| Pandas (`read_csv` + `groupby`) | 4091.8 | 3246.8 | 3974.7 | 4316.3 | 3,079,948 | 4954.4 |

## W5b: 10,000,000-Row (41 MiB) Zstd Parquet Filter + GroupBy/Sort

`benchmarks/w5_scale_10m_analytics.dana` (`parquet` mode): 10M rows, Zstd Parquet decode, HTTP status filter, 40-group aggregate.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (streaming Read+Seek Zstd Parquet + Arc<[T]> VM) | 1894.0 | n/a | 1872.1 | 2229.2 | 5,279,950 | 1754.9 |
| DuckDB (streaming `read_parquet` + SQL agg) | 241.0 | 88.3 | 218.4 | 298.6 | 113,196,507 | 109.8 |
| Polars (lazy `scan_parquet`) | 321.0 | 79.4 | 302.6 | 447.1 | 125,989,393 | 328.8 |
| Pandas (`read_parquet` + `groupby`) | 3971.3 | 2846.7 | 3820.8 | 4596.8 | 3,512,876 | 4672.0 |

## Exact Output Parity Checks

- **W1 (`w1_summary.csv`):** 32/32 groups matched across all 5 engines (0-ulp `Decimal` equality vs stdlib; `< 1e-9` parity vs DuckDB/Polars/Pandas).
- **W2 (`w2_summary.csv`):** 40/40 `(department, channel)` groups matched across all 5 engines.
- **W3 (`w3_summary.csv`):** 24/24 published cells matched across all 5 engines; `RareStudies` suppressed cleanly.
- **W4 (`w4_stats.csv`, `w4_zones.csv`, `w4_report.html`, `w4_clean.parquet`):** Exact `clean_rows=180,000`, 6/6 zone aggregates, and `< 1e-9` stats parity across all 5 engines.
- **W5a (`1106 MiB` / 10M-row CSV):** 40/40 `(region, service)` groups matched cleanly across Dana, DuckDB, Polars, and Pandas.
- **W5b (`41 MiB` / 10M-row Zstd Parquet):** 40/40 `(region, service)` groups matched W5a and all engines (Dana, DuckDB, Polars, Pandas).

## W3 Parameterized SQLite Pushdown Verification (`dana explain`)

```text
verification tier: core-v1.0-lean-verified
== fn department_term_summary ==
-- plan #0 (dialect: sqlite) --
[LOGICAL PLAN]
  Window([rolling_3t_gpa])
    Sort([department:Asc, age_band:Asc, term_seq:Asc])
      SuppressSmallGroups(min=5, mode=Drop)
        HashAggregate([students:CountDistinct, enrollments:Count, avg_gpa:Mean])
          GroupBy([department, age_band, term_seq])
            Derive([age_band])
              Select([student_id, department, term_seq, age_years, grade_points])
                Filter
                  SourceDB(StudentEnrollment)
[OPTIMIZED PLAN] (fused=0, pushed=0, pruned=0, dead=0, limits=0)
  Window([rolling_3t_gpa])
    Sort([department:Asc, age_band:Asc, term_seq:Asc])
      SuppressSmallGroups(min=5, mode=Drop)
        HashAggregate([students:CountDistinct, enrollments:Count, avg_gpa:Mean])
          GroupBy([department, age_band, term_seq])
            Derive([age_band])
              Select([student_id, department, term_seq, age_years, grade_points])
                Filter
                  SourceDB(StudentEnrollment)
[SQL PUSHDOWN -> sqlite] (db=Registrar, bind=__dana_pushdown_0, ops=[SourceDB(StudentEnrollment) -> Filter -> Select([student_id, department, term_seq, age_years, grade_points]) -> Derive([age_band]) -> GroupBy([department, age_band, term_seq]) -> Summarize([students:CountDistinct, enrollments:Count, avg_gpa:Mean])])
  SELECT "department" COLLATE BINARY AS "department", "age_band" COLLATE BINARY AS "age_band", "term_seq" AS "term_seq", COUNT(DISTINCT "student_id") AS "students", COUNT(*) AS "enrollments", AVG(CAST("grade_points" AS REAL)) AS "avg_gpa", COUNT(*) AS "__dana_gm_rows", COUNT(DISTINCT "student_id") AS "__dana_gm_dist" FROM (SELECT "student_id" AS "student_id", "department" AS "department", "term_seq" AS "term_seq", "grade_points" AS "grade_points", (CASE WHEN ("age_years" < ?) THEN ? WHEN ("age_years" < ?) THEN ? WHEN ("age_years" < ?) THEN ? ELSE ? END) AS "age_band" FROM "StudentEnrollment" WHERE ("active?" AND ("term_year" >= ?))) AS "_q1" GROUP BY "department" COLLATE BINARY, "age_band" COLLATE BINARY, "term_seq" ORDER BY "department" COLLATE BINARY ASC NULLS FIRST, "term_seq" ASC NULLS FIRST, "age_band" COLLATE BINARY ASC NULLS FIRST
[PARAMETERS]
  ?1 = Int(22)
  ?2 = Text("under_22")
  ?3 = Int(30)
  ?4 = Text("22_to_29")
  ?5 = Int(45)
  ?6 = Text("30_to_44")
  ?7 = Text("45_plus")
  ?8 = Int(2024)
[PUSHDOWN BOUNDARY: suppress_small_groups enforces k-anonymity locally over SQL-aggregated groups]
[LOCAL VM SUFFIX]
  Window([rolling_3t_gpa])
    Sort([department:Asc, age_band:Asc, term_seq:Asc])
      SuppressSmallGroups(min=5, mode=Drop)
        SourceExpr
[SENSITIVITY PROVENANCE]
  ENTER SourceDB(StudentEnrollment): tags=[ferpa, pii], cols=[student_id:[pii], student_email:[pii], age_years:[ferpa], grade_points:[ferpa]], row_tags=[]
  DROP_COL Select([student_id, department, term_seq, age_years, grade_points]): removed tagged cols [student_email:[pii]]
  BUCKET Derive(age_band <- age_years): tags=[ferpa], bucketed=true (eligible for clearance under suppress_small_groups)
  PROPAGATE GroupBy([department, age_band, term_seq]): key tags [ferpa] -> row_tags=[ferpa]
  PROPAGATE Summarize: row_tags=[ferpa, pii], aggs=[students(CountDistinct,Blending)=[ferpa, pii], enrollments(Count,Blending)=[ferpa], avg_gpa(Mean,Blending)=[ferpa]]
  CLEAR SuppressSmallGroups(min=5, mode=Drop): cleared [ferpa, pii] (remaining=[])
  OUTPUT: PUBLIC (no sensitivity tags remaining)
```

## Honest Engineering Analysis

1. **Warm Engine vs. Cold CLI Startup:** Removing Python's interpreter + package import cost (~150–300 ms) gives true engine comparisons: on W1 exact-Decimal ETL, `dana run` (309.8 ms cold/total, 76.6 MiB RSS) beats vectorized Pandas (`np.select`: 954.4 ms warm) cleanly while trailing warm Polars (40.0 ms) and warm DuckDB (200.4 ms), yet staying within 11–51 ms on cold end-to-end CLI latency — despite computing exact 128-bit `Decimal` arithmetic rather than `float64`.
2. **Database Pushdown Lead (W3):** Native C/SQLite amalgamation + parameterized SQL pushdown keeps Dana at **91.8 ms / 18.1 MiB RSS**, outperforming DuckDB `LOAD sqlite` warm (132.9 ms), Polars, and Pandas with zero runtime dependencies and static `[pii]`/`[ferpa]` proofs.
3. **Post-Step-3 10M-Row Scale Analysis (1106 MB CSV, 41 MB Zstd Parquet):** Because `w5_scale_10m_analytics.dana` binds `events` across both `analyze_telemetry(events)` and `events.count()`, Dana keeps the 8-column `VmTable` live in RAM while benefiting from Step 3's `Arc<[T]>` zero-copy column sharing and `Read + Seek` Parquet chunk decoding, putting W5a (10M-row CSV) at **6291.0 ms / 1676.6 MiB RSS** (vs. DuckDB warm 1131.8 ms / 581.2 MiB, Polars warm 519.0 ms / 926.7 MiB) and W5b (10M-row Zstd Parquet) at **1894.0 ms / 1754.9 MiB RSS** (vs. DuckDB warm 88.3 ms, Polars warm 79.4 ms). Single-consumer streaming count pipelines (`make gate-wave4` / `dana q` via `MorselPool` `CountScan`) scan 10.77M-row / 1 GB CSVs in `< 40 MiB` peak RSS, and `--memory-limit` spills encrypted Zstd batches out-of-core.

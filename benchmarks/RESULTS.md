# Dana v0.7.3 End-to-End & Warm-Engine Benchmarks

Reproducible pipeline benchmarks comparing **Dana v0.7.3 (pre-1.0, Zero-Crate Rust)** against **DuckDB**, **Polars (lazy)**, **Pandas (vectorized NumPy)**, and **Python stdlib / `sqlite3`** across six workloads (including **W5: 10,000,000-row / 1+ GB CSV and Zstd Parquet**).

## Methodology & Environment

- **CPU:** AMD EPYC 9554P 64-Core Processor (8 logical cores)
- **Memory:** 31.3 GiB
- **OS:** Linux 6.12.115 (x86_64)
- **Toolchain:** `rustc 1.100.0 (0ef1bc386 2026-11-09)` (`target/release/dana`, zero external Rust crates)
- **Baselines:** DuckDB `2.0.1` (standalone `duckdb` CLI on PATH: `not installed`), Polars `2.2.0` (lazy `scan_csv`/`scan_parquet`), Pandas `3.1.1` + NumPy `2.5.5` (`np.select`/`np.where`), PyArrow `26.0.1`, Python `3.15.2` (isolated in `/tmp/dana-bench-venv`).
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
| W1: CSV + UDF ETL | 500,500 | **289.7** | 249.2 | 220.9 | 1350.1 | 1288.8 | 1.16× slower | 1.31× slower |
| W2: 500k×50k Join + UDF | 500,000 | **90.8** | 158.6 | 208.8 | 459.1 | 939.3 | **1.75× faster** | **2.30× faster** |
| W3: SQLite + FERPA Privacy | 250,000 | **87.8** | 246.1 | 317.3 | 483.6 | 154.9 | **2.80× faster** | **3.61× faster** |
| W4: Parquet + Stats + HTML | 200,000 | **68.3** | 272.9 | 191.1 | 426.7 | 560.1 | **4.00× faster** | **2.80× faster** |
| W5a: 10M-Row CSV (1.1 GiB) | 10,000,000 | **6956.7** | 622.1 | 601.6 | 3133.5 | n/a | 11.18× slower | 11.56× slower |
| W5b: 10M-Row Parquet | 10,000,000 | **2440.9** | 178.0 | 238.3 | 3110.7 | n/a | 13.71× slower | 10.24× slower |

## Headline Results B — Warm In-Process Engine vs. `dana run` CLI

| Workload | Rows | Dana v0.7.3 CLI (ms) | DuckDB Warm (ms) | Polars Lazy Warm (ms) | Pandas Warm (ms) | Dana vs. DuckDB Warm | Dana vs. Polars Warm |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| W1: CSV + UDF ETL | 500,500 | **289.7** | 126.6 | 32.5 | 930.0 | 2.29× slower | 8.90× slower |
| W2: 500k×50k Join + UDF | 500,000 | **90.8** | 35.7 | 18.8 | 100.6 | 2.54× slower | 4.82× slower |
| W3: SQLite + FERPA Privacy | 250,000 | **87.8** | 131.4 | 140.9 | 162.6 | **1.50× faster** | **1.60× faster** |
| W4: Parquet + Stats + HTML | 200,000 | **68.3** | 145.5 | 17.4 | 71.6 | **2.13× faster** | 3.92× slower |
| W5a: 10M-Row CSV (1.1 GiB) | 10,000,000 | **6956.7** | 526.7 | 284.0 | 2726.2 | 13.21× slower | 24.49× slower |
| W5b: 10M-Row Parquet | 10,000,000 | **2440.9** | 50.5 | 35.2 | 2592.8 | 48.38× slower | 69.27× slower |

## Kernel Peak RSS Comparison (MiB, Lower Is Better)

| Workload | Dana v0.7.3 (MiB) | DuckDB (MiB) | Polars Lazy (MiB) | Pandas (MiB) | Python stdlib (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| W1: CSV + UDF ETL | **117.8** | 145.0 | 184.4 | 323.7 | 22.4 |
| W2: 500k×50k Join + UDF | **100.6** | 101.8 | 162.4 | 251.3 | 36.1 |
| W3: SQLite + FERPA Privacy | **15.0** | 99.5 | 96.3 | 154.0 | 25.4 |
| W4: Parquet + Stats + HTML | **54.3** | 122.9 | 126.4 | 208.7 | 242.0 |
| W5a: 10M-Row CSV (1.1 GiB) | **3121.7** | 583.5 | 921.4 | 4914.3 | n/a |
| W5b: 10M-Row Parquet | **3305.4** | 111.3 | 340.7 | 4673.2 | n/a |

## Dana v0.3.0 -> v0.7.3 Speedup & Peak-RSS Improvement

| Workload | v0.3.0 Median (ms) | v0.7.3 Median (ms) | Latency Speedup | v0.3.0 Peak RSS (MiB) | v0.7.3 Peak RSS (MiB) | Peak-RSS Reduction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| W1: CSV + UDF ETL | 3602.9 | **289.7** | **12.44× faster** | 1325.1 | **117.8** | **11.25× smaller (−91.1%)** |
| W2: 500k×50k Join + UDF | 1504.0 | **90.8** | **16.56× faster** | 781.8 | **100.6** | **7.77× smaller (−87.1%)** |
| W3: SQLite + FERPA Privacy | 127.1 | **87.8** | **1.45× faster** | 29.0 | **15.0** | **1.93× smaller (−48.3%)** |
| W4: Parquet + Stats + HTML | 1110.2 | **68.3** | **16.26× faster** | 350.1 | **54.3** | **6.45× smaller (−84.5%)** |

## W1: 500,000-Row CSV Quarantine + Pure Dana UDF + GroupBy/Sort

`benchmarks/w1_csv_udf_etl.dana`: exact-Decimal UDF, bad-row quarantine, 32-group aggregate, descending sort.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (exact `Decimal`, columnar CSV + inlined UDF) | 289.7 | n/a | 284.2 | 297.4 | 1,727,765 | 117.8 |
| DuckDB (SQL `read_csv` + `CASE` + `GROUP BY`) | 249.2 | 126.6 | 248.3 | 259.4 | 3,952,815 | 145.0 |
| Polars (lazy `scan_csv` + `pl.when` expr) | 220.9 | 32.5 | 213.9 | 229.2 | 15,382,036 | 184.4 |
| Pandas (vectorized `np.select` + `groupby`) | 1350.1 | 930.0 | 1264.4 | 1369.4 | 538,157 | 323.7 |
| Python stdlib (`csv` + `decimal.Decimal`) | 1288.8 | n/a | 1281.1 | 1323.8 | 388,336 | 22.4 |

## W2: 500,000-Row Fact × 50,000-Row Dim Parquet Join + UDF + Agg

`benchmarks/w2_columnar_join_analytics.dana`: Zstd Parquet N:1 checked join, margin UDF, 40-group aggregate.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (columnar Zstd Parquet + checked N:1 join) | 90.8 | n/a | 89.5 | 93.2 | 5,505,912 | 100.6 |
| DuckDB (`read_parquet` SQL join + agg) | 158.6 | 35.7 | 156.4 | 159.6 | 13,986,696 | 101.8 |
| Polars (lazy `scan_parquet` + `join(validate='m:1')`) | 208.8 | 18.8 | 201.7 | 210.9 | 26,536,415 | 162.4 |
| Pandas (`read_parquet` + `np.where` + `merge`) | 459.1 | 100.6 | 453.8 | 476.4 | 4,969,319 | 251.3 |
| Python stdlib (CSV mirror + `dict` join) | 939.3 | n/a | 916.6 | 1008.4 | 532,292 | 36.1 |

## W3: 250,000-Row SQLite Pushdown + `[pii]`/`[ferpa]` Suppression + Rolling Window

`benchmarks/w3_sqlite_pushdown_privacy.dana`: SQLite pushdown, age bucketing, k>=5 distinct-student suppression, 3-term rolling mean.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (vendored SQLite 3.47.2 pushdown + FERPA proof) | 87.8 | n/a | 86.7 | 88.4 | 2,846,669 | 15.0 |
| DuckDB (`LOAD sqlite` + `ATTACH` + SQL window) | 246.1 | 131.4 | 238.7 | 272.6 | 1,902,390 | 99.5 |
| Polars (`read_database` + lazy rolling window) | 317.3 | 140.9 | 314.5 | 323.2 | 1,774,494 | 96.3 |
| Pandas (`read_sql_query` + `pd.cut` + `rolling`) | 483.6 | 162.6 | 480.6 | 498.2 | 1,537,654 | 154.0 |
| Python stdlib (`sqlite3` + Python loop) | 154.9 | n/a | 154.5 | 159.7 | 1,613,812 | 25.4 |

## W4: 200,000-Row Native Zstd Parquet Round-Trip + Stats + Profile + HTML Report

`benchmarks/w4_parquet_stats_report.dana`: Zstd Parquet round-trip, Pearson correlation, OLS regression, profile, SVG/HTML5 report.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (columnar Zstd Parquet + `Stats` + SVG/HTML5) | 68.3 | n/a | 66.7 | 70.8 | 2,928,623 | 54.3 |
| DuckDB (Parquet filter/Zstd copy + `CORR`/`REGR_*` + HTML) | 272.9 | 145.5 | 268.8 | 279.4 | 1,375,017 | 122.9 |
| Polars (lazy `scan_parquet` + `corr`/`cov` + HTML) | 191.1 | 17.4 | 189.1 | 197.4 | 11,482,649 | 126.4 |
| Pandas (`read_parquet`/`to_parquet` + NumPy OLS + HTML) | 426.7 | 71.6 | 413.5 | 449.2 | 2,794,612 | 208.7 |
| Python (`pyarrow` Parquet + Python stats/HTML) | 560.1 | n/a | 545.4 | 613.4 | 357,094 | 242.0 |

## W5a: 10,000,000-Row (1106 MiB) CSV Filter + GroupBy/Sort

`benchmarks/w5_scale_10m_analytics.dana` (`csv` mode): 10M rows, HTTP status filter, 40-group `(region, service)` aggregate, descending sort.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (columnar CSV reader + materialized VM) | 6956.7 | n/a | 6870.2 | 6978.5 | 1,437,466 | 3121.7 |
| DuckDB (streaming `read_csv` + SQL agg) | 622.1 | 526.7 | 594.2 | 647.5 | 18,986,328 | 583.5 |
| Polars (lazy streaming `scan_csv`) | 601.6 | 284.0 | 598.4 | 683.8 | 35,208,855 | 921.4 |
| Pandas (`read_csv` + `groupby`) | 3133.5 | 2726.2 | 3110.1 | 3232.9 | 3,668,100 | 4914.3 |

## W5b: 10,000,000-Row (41 MiB) Zstd Parquet Filter + GroupBy/Sort

`benchmarks/w5_scale_10m_analytics.dana` (`parquet` mode): 10M rows, Zstd Parquet decode, HTTP status filter, 40-group aggregate.

| Engine | Cold Median (ms) | Warm Median (ms) | Min (ms) | Max (ms) | Throughput (rows/s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dana v0.7.3 (columnar Zstd Parquet + materialized VM) | 2440.9 | n/a | 2421.7 | 2469.6 | 4,096,848 | 3305.4 |
| DuckDB (streaming `read_parquet` + SQL agg) | 178.0 | 50.5 | 176.5 | 182.6 | 198,187,861 | 111.3 |
| Polars (lazy `scan_parquet`) | 238.3 | 35.2 | 227.6 | 243.9 | 283,789,286 | 340.7 |
| Pandas (`read_parquet` + `groupby`) | 3110.7 | 2592.8 | 3017.7 | 3226.7 | 3,856,768 | 4673.2 |

## Exact Output Parity Checks

- **W1 (`w1_summary.csv`):** 32/32 groups matched across all 5 engines (0-ulp `Decimal` equality vs stdlib; `< 1e-9` parity vs DuckDB/Polars/Pandas).
- **W2 (`w2_summary.csv`):** 40/40 `(department, channel)` groups matched across all 5 engines.
- **W3 (`w3_summary.csv`):** 24/24 published cells matched across all 5 engines; `RareStudies` suppressed cleanly.
- **W4 (`w4_stats.csv`, `w4_zones.csv`, `w4_report.html`, `w4_clean.parquet`):** Exact `clean_rows=180,000`, 6/6 zone aggregates, and `< 1e-9` stats parity across all 5 engines.
- **W5a (`1106 MiB` / 10M-row CSV):** 40/40 `(region, service)` groups matched cleanly across Dana, DuckDB, Polars, and Pandas.
- **W5b (`41 MiB` / 10M-row Zstd Parquet):** 40/40 `(region, service)` groups matched W5a and all engines (Dana, DuckDB, Polars, Pandas).

## W3 Parameterized SQLite Pushdown Verification (`dana explain`)

```text
verification tier: surface-checked (outside Core IR v0.1: a `promise` check)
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
  SELECT "department" AS "department", "age_band" AS "age_band", "term_seq" AS "term_seq", COUNT(DISTINCT "student_id") AS "students", COUNT(*) AS "enrollments", AVG(CAST("grade_points" AS REAL)) AS "avg_gpa", COUNT(*) AS "__dana_gm_rows", COUNT(DISTINCT "student_id") AS "__dana_gm_dist" FROM (SELECT "student_id" AS "student_id", "department" AS "department", "term_seq" AS "term_seq", "age_years" AS "age_years", "grade_points" AS "grade_points", (CASE WHEN ("age_years" < ?) THEN ? WHEN ("age_years" < ?) THEN ? WHEN ("age_years" < ?) THEN ? ELSE ? END) AS "age_band" FROM "StudentEnrollment" WHERE ("active?" AND ("term_year" >= ?))) AS "_q1" GROUP BY "department", "age_band", "term_seq"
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

1. **Warm Engine vs. Cold CLI Startup:** Removing Python's interpreter + package import cost (~150–300 ms) gives true engine comparisons: on W1 exact-Decimal ETL, `dana run` (289.7 ms cold/total, 117.8 MiB RSS) beats vectorized Pandas (`np.select`: 930.0 ms warm) cleanly while trailing warm Polars (32.5 ms) and warm DuckDB (126.6 ms), yet staying within 40–69 ms on cold end-to-end CLI latency — despite computing exact 128-bit `Decimal` arithmetic rather than `float64`.
2. **Database Pushdown Lead (W3):** Native C/SQLite amalgamation + parameterized SQL pushdown keeps Dana at **87.8 ms / 15.0 MiB RSS**, outperforming DuckDB `LOAD sqlite` warm (131.4 ms), Polars, and Pandas with zero runtime dependencies and static `[pii]`/`[ferpa]` proofs.
3. **Honest W5 10M-Row Scale Gap (1106 MB CSV, 41 MB Zstd Parquet) — Pre-Step-3 Baseline:** Right now Dana's `VmTable` still materializes all scanned columns across batches in RAM before `HashAggregate`, putting W5a (10M-row CSV) at **6956.7 ms / 3121.7 MiB RSS** (vs. DuckDB warm 526.7 ms / 583.5 MiB, Polars warm 284.0 ms / 921.4 MiB) and W5b (10M-row Zstd Parquet) at **2440.9 ms / 3305.4 MiB RSS** (vs. DuckDB warm 50.5 ms, Polars warm 35.2 ms). Closing this streaming-morsel & RSS gap (`< 1.0 s`, `< 150 MiB` RSS) is the explicit engineering target of Step 3.

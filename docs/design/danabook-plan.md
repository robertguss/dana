# DanaBook Implementation Plan — AI-Native Reactive Data Notebook & Explorer

> **Status:** Approved (`2026-11-28`) — Phase 1 actively in execution
> **Parent Vision:** [ecosystem-vision.md](ecosystem-vision.md)

## Goal Description

Build **DanaBook**: a fast, single-binary, **AI-native reactive data notebook and explorer** uniting **Dana**, **Arvo**, **MoDB**, and **MoBrowse** into one cohesive workspace—while establishing the reusable **`dana kernel`** + **`arvo-dana`** foundation for the **WTS Institutional Analytics App** next.

- **Human Studio:** Open any CSV/TSV/JSONL (`.gz`/`.zst`), Apache Parquet, Excel `.xlsx`, SQLite (`--attach`), PostgreSQL (`schema.lock`), or MoDB source (`danabook open sales.csv`) with instant paginated grids over 1M+ rows, column `profile()` sparklines, interactive SVG charts, live SQL pushdown inspection (`explain`), 1-click schema inference, and compiler-enforced `[pii]`/`[ferpa]` redaction.
- **First-Class AI Co-Piloting via MCP:** Native **Streamable HTTP MCP (`2025-03-26`) at `POST /mcp`** (built on `Arvo.Mcp`, plus thin `danabook mcp` stdio bridge) exposing 16 concise tools and 4 resources so Claude Code, Codex, T3 Code, Mosh, or Cursor can inspect schemas/profiles, author and run reactive cells, query bounded slices, branch inside **MoDB Speculative `World`s**, and export verified `.dana` modules while streaming live updates into the user's browser via SSE (`Arvo.Modb.LiveFeeds` + `Arvo.Sse`).

## Approved Architecture Choices

1. **Repo & Engine Architecture:** Warm, zero-crate **`dana kernel`** (loopback HTTP/JSON with in-memory `Arc<VmTable>` cell caching + reactive DAG) inside [`/home/exedev/code/dana`](https://github.com/robertguss/dana), reusable **`arvo-dana`** Mo bridge package, and new sibling repo **`/home/exedev/code/danabook`** on **Arvo + MoDB + React 19 + Tailwind v4**.
2. **AI Collaboration & MCP:** Streamable HTTP `POST /mcp` + live SSE UI updates + **MoDB Speculative `World` AI scratchpad branches** + thin `danabook mcp` stdio wrapper (no embedded web chat sidebar in v1).
3. **Auth & Privacy Posture:** Zero-friction local loopback (`127.0.0.1`) by default (`danabook open file.csv`), with strict automatic `[REDACTED:<tags>]` redaction and `dana.policy` ceilings enforced in Rust before JSON leaves the kernel; optional `DANABOOK_AUTH=allowlist|full` (`Arvo.Auth`) for shared deployments.
4. **Phase Ordering:** Bundle the 4 `v0.7.3` DX & testability fixes (assert line/diffs, `Console.fake().printed_tables` + `crosstab`, `Files.fake_writer`/`DB.fake_write_table`, and `dana guide` docs) into Phase 1 alongside `dana kernel`, leaving `formal/`, `grammar/`, `src/syntax/`, `src/core/`, and `src/oracle/` untouched.

## Phases

- **Phase 1 (`/home/exedev/code/dana`):** `v0.7.3` DX polish + zero-crate reactive `dana kernel` (`src/kernel/{mod,dag,protocol,export,server}.rs`, `dana run --json`, `tests/kernel_e2e.rs`).
- **Phase 2 (`/home/exedev/code/danabook/packages/arvo-dana`):** Reusable typed Mo HTTP/JSON client (`Json.schema[T]()` contracts + `Network.fake` unit tests + RBAC->`dana.policy` helpers).
- **Phase 3 (`/home/exedev/code/danabook/src/`):** MoDB single-file notebook/cell/source/snapshot/audit/BM25/TimeTravel/World store, Arvo Inertia v2 + SSE routes, and 16-tool / 4-resource `Arvo.Mcp` server.
- **Phase 4 (`/home/exedev/code/danabook/frontend/`):** Inertia v2 + React 19 + Tailwind v4 Studio UI (`Home`, `Notebook`, `DataExplorer`, `DanaEditor`, paginated `DataGrid`, `ProfileCards`, `ChartViewer`, `ExplainViewer`, `WorldDiffDrawer`, `HistoryDrawer`, `McpModal`).
- **Phase 5 (`danabook` CLI & Full Verification):** `danabook open|serve|mcp`, Vite + Vitest + `mo test` + `Mobrowse.Arvo` desktop/mobile E2E + live MCP + FERPA redaction verification.

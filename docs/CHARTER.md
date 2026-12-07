# Dana v2 charter

The first release scope below governs the Dana v2 redesign. The [guarantee ledger](GUARANTEE-LEDGER.md) records the evidence and limits of the current implementation.

1. **Protect records from the author.** An agent writes and runs ETL and may actively probe data. A human must be able to audit schema, source, sink, policy, explanation and preview in seconds. The host owns permissions, source classifications, credentials and release approvals outside agent control. Deny undeclared access. Protect diagnostics and metadata too.
2. **Keep execution declarative.** A file describes an acyclic graph of tags, schemas, sources, pipelines, pure scalar helpers, sinks and offline tests. One expression language applies throughout. Only boundary adapters perform external effects.
3. **Own the supply chain.** During Phase 0, the entire Rust package has zero external crates, including build and development dependencies. Starting with the Phase 1 workspace split, `crates/dana-core` must have zero external crates and forbid unsafe code. It owns the frontend, typed IR and checker, canonical digest, reference oracle, observer and MCP privacy firewall. `crates/dana-exec` consumes checked IR and owns execution and I/O. It may use development dependencies for testing and fuzzing and admit runtime adapter dependencies through explicit `cargo-vet` review. Evaluate one bounded adapter experiment before replacing working code. Require safe Rust outside minimal audited shims. Native dependencies are limited to SHA-256-verified static SQLite 3.54.1, OpenSSL 3, zlib and zstd. Dana has no package registry.
4. **Execute the checked representation.** One typed IR connects Rust, Lean, the row oracle, optimizer, SQL and streaming engine. Reject unsupported behavior. Verify equivalence before enabling fast paths.
5. **Prove a small honest core.** Prove type safety, confidentiality and independent integrity non-interference, and semantic grain against evaluated bags. Test and fuzz the surrounding adapters. Never imply end-to-end proof.
6. **Bound the product.** Add only what a regulated pipeline needs. Require adversarial review and human sign-off at every phase.

## First release

Read and upsert SQLite and PostgreSQL with reviewed `schema.lock` and parameterized SQL pushdown. Handle CSV/TSV with gzip or zstd and quarantine, JSON arrays, JSONL, and flat Parquet. External extractors land data as staged files for Dana to ingest under host policy. Transform, test and release under the reference and privacy rules.

Expose `check`, `run`, `dry-run`, `explain`, `test`, `format`, `schema-sync`, `infer-schema`, `fake`, `guide` and the separate privacy-filtered `dana mcp` transport.

## Limits

No general-purpose scripting, ambient I/O, arbitrary SQL, dynamic endpoints or plug-ins. Defer interactive tooling, presentation, extra codecs, cloud storage, signing and application integrations until demonstrated need. Applications live outside this repository. No promise of anonymity against auxiliary data, malicious hosts or physical side channels. Human release review is essential.

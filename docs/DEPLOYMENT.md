# Reference Linux Host Deployment

Dana separates **agent authoring** (`dana mcp`) from **regulated execution** (`dana run --allow-export`) across two unprivileged OS users, two hardened `systemd` units, and an owner-only pre-effect ledger (`dana.ledger`).

## OS User & Filesystem Isolation

| Path | Owner | Mode | `dana-agent` (`dana mcp`) | `dana-host` (`dana run`) |
| --- | --- | --- | --- | --- |
| `/srv/dana/workspace` | `dana-agent:dana-agent` | `0750` | Read-only (via `ReadOnlyPaths`) | Read-only |
| `/etc/dana/public-meta` | `root:dana-agent` | `0750` (`0640` files) | Read-only (sanitized policy/lock copies) | No need |
| `/etc/dana/policy` | `root:dana-host` | `0750` (`0640` files) | `InaccessiblePaths` | Read-only |
| `/etc/dana/secrets` | `dana-host:dana-host` | `0700` (`0600` files) | `InaccessiblePaths` | Read-only |
| `/etc/dana/jobs` | `root:dana-host` | `0750` (`0640` `*.env`) | `InaccessiblePaths` | Read-only |
| `/var/lib/dana/data` | `dana-host:dana-host` | `0700` (`0600` files) | `InaccessiblePaths` | Read-write |
| `/var/lib/dana/ledger` | `dana-host:dana-host` | `0700` (`0600` `dana.ledger`) | `InaccessiblePaths` | Read-write |

The reference units live in [deploy/systemd/dana-mcp.socket](../deploy/systemd/dana-mcp.socket), [deploy/systemd/dana-mcp@.service](../deploy/systemd/dana-mcp@.service), and [deploy/systemd/dana-run@.service](../deploy/systemd/dana-run@.service) (with `SupplementaryGroups=dana-agent` so `dana-host` can read `0750` `/srv/dana/workspace`), with the host wrapper in [deploy/host-run.sh](../deploy/host-run.sh).

## Installation

1. Create dedicated system users (granting `dana-host` read-only `dana-agent` group membership so both `dana-run@.service` and manual `sudo -u dana-host` recovery can read `0750` `/srv/dana/workspace`):
   ```bash
   useradd --system --no-create-home --shell /usr/sbin/nologin dana-agent
   useradd --system --no-create-home --shell /usr/sbin/nologin dana-host
   usermod -aG dana-agent dana-host
   ```
2. Create isolated directories with owner-only modes on regulated paths:
   ```bash
   install -d -o dana-agent -g dana-agent -m 0750 /srv/dana/workspace
   install -d -o root -g dana-agent -m 0750 /etc/dana/public-meta
   install -d -o root -g dana-host -m 0750 /etc/dana/policy /etc/dana/jobs
   install -d -o dana-host -g dana-host -m 0700 /etc/dana/secrets /var/lib/dana/data /var/lib/dana/ledger
   ```
3. Install the `dana` binary, wrapper script, and `systemd` units:
   ```bash
   install -m 0755 target/release/dana /usr/local/bin/dana
   install -d -m 0755 /usr/local/libexec/dana
   install -m 0755 deploy/host-run.sh /usr/local/libexec/dana/host-run.sh
   install -m 0644 deploy/systemd/dana-mcp.socket /etc/systemd/system/dana-mcp.socket
   install -m 0644 deploy/systemd/dana-mcp@.service /etc/systemd/system/dana-mcp@.service
   install -m 0644 deploy/systemd/dana-run@.service /etc/systemd/system/dana-run@.service
   systemctl daemon-reload
   systemctl enable --now dana-mcp.socket
   ```

## Operator Release & Pinning Workflow

1. **Inspect the plan and release coordinates:**
   ```bash
   dana explain --json --policy /etc/dana/policy/dana.policy --lock /etc/dana/policy/schema.lock /srv/dana/workspace/job.dana
   ```
2. **Approve exact per-sink / per-plan releases and cross-run budgets** in `/etc/dana/policy/dana.policy`:
   ```text
   allow release "<64-hex-digest>" sink public_summary plan 3 "quarterly_board" coarser [month] [pii]
   release_budget file "reports/public_summary.csv" 12
   ```
3. **Pin SHA-256 digests** in `/etc/dana/jobs/<job>.env` (`0640`, owned by `root:dana-host`):
   ```bash
   DANA_JOB_FILE=/srv/dana/workspace/job.dana
   DANA_POLICY_PATH=/etc/dana/policy/dana.policy
   DANA_EXPECTED_POLICY_SHA256=<sha256sum of dana.policy>
   DANA_LOCK_PATH=/etc/dana/policy/schema.lock
   DANA_EXPECTED_LOCK_SHA256=<sha256sum of schema.lock>
   DANA_INPUT_MANIFEST=/etc/dana/jobs/job.inputs.sha256
   ```
   Inject database passwords or HMAC keys via `fnox` (`DANA_USE_FNOX=1`), owner-only `--secret-file`, or PostgreSQL `password_file` (never raw secrets on argv).
4. **Run the job:**
   ```bash
   systemctl start dana-run@quarterly-report.service
   ```

## Multi-Sink Crash Recovery Runbook

Every regulated `dana run --allow-export` requires `--ledger PATH` (or `DANA_LEDGER`) and writes an `fsync`'d `prepared` record under an exclusive OS file lock before committing any sink, followed by one `sink_committed` record per sink and a terminal `committed` or `failed` record.

If a multi-sink run fails partway through commit (for example, sink 0 commits a file while sink 1 encounters a transient database outage):

1. **Inspect incomplete runs and budget usage:**
   ```bash
   sudo -u dana-host /usr/local/bin/dana ledger status --ledger /var/lib/dana/ledger/dana.ledger
   ```
   Use `--json` for machine-readable output. Note the reported `run_id`, `committed` sinks, and `pending` sinks.
2. **Resolve the transient sink issue** without altering inputs, policy, lock, or job source.
3. **Resume the exact run** (skips already-committed sinks, verifies zero input/policy/lock/program drift, and does not double-charge `release_budget`):
   ```bash
   sudo -u dana-host /usr/local/libexec/dana/host-run.sh quarterly-report --resume <32-hex-run-id>
   ```
4. **Confirm clean terminal state:**
   ```bash
   sudo -u dana-host /usr/local/bin/dana ledger status --ledger /var/lib/dana/ledger/dana.ledger
   ```

## Trust Boundaries

- The host Linux kernel, `root`, and the `dana-host` operator account remain in the trusted computing base.
- `dana mcp` runs under `dana-agent` with `PrivateNetwork=yes`, `InaccessiblePaths` on `/var/lib/dana` and `/etc/dana/secrets`, and explicitly rejects `--ledger`, `--resume`, `--idempotency-key`, `--input-manifest`, and `DANA_LEDGER`.
- Pre-effect `prepared` accounting ensures a crash or forced failure after preparation still consumes `release_budget`, preventing crash-retry budget exhaustion bypasses.
- All durable sinks (`file`, `db_upsert`) commit before visible `stdout` sinks are written and acknowledged; `stdout` itself is non-transactional, so a hard crash (`SIGKILL`) between `write(1)` and the `sink_committed` `fsync` leaves an unavoidable delivery ambiguity that operators resolve via `dana ledger status`.

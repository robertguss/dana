#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 1 ]]; then
  echo "usage: host-run.sh <job-name> [extra dana run args...]" >&2
  exit 2
fi

job_name="$1"
shift

if [[ ! "${job_name}" =~ ^[A-Za-z0-9._-]+$ ]]; then
  echo "invalid job name" >&2
  exit 2
fi

env_file="${DANA_JOBS_DIR:-/etc/dana/jobs}/${job_name}.env"
if [[ ! -f "${env_file}" || -L "${env_file}" ]]; then
  echo "missing or invalid job manifest: ${env_file}" >&2
  exit 2
fi

set -a
source "${env_file}"
set +a

: "${DANA_JOB_FILE:?DANA_JOB_FILE is required in ${env_file}}"
: "${DANA_POLICY_PATH:?DANA_POLICY_PATH is required in ${env_file}}"
: "${DANA_EXPECTED_POLICY_SHA256:?DANA_EXPECTED_POLICY_SHA256 is required in ${env_file}}"

dana_bin="${DANA_BIN:-/usr/local/bin/dana}"
ledger_path="${DANA_LEDGER:-/var/lib/dana/ledger/dana.ledger}"
data_root="${DANA_ROOT:-/var/lib/dana/data}"

args=(
  run
  --allow-export
  --ledger "${ledger_path}"
  --root "${data_root}"
  --policy "${DANA_POLICY_PATH}"
  --expected-policy-sha256 "${DANA_EXPECTED_POLICY_SHA256}"
)

if [[ -n "${DANA_LOCK_PATH:-}" ]]; then
  : "${DANA_EXPECTED_LOCK_SHA256:?DANA_EXPECTED_LOCK_SHA256 is required when DANA_LOCK_PATH is set}"
  args+=(--lock "${DANA_LOCK_PATH}" --expected-lock-sha256 "${DANA_EXPECTED_LOCK_SHA256}")
fi

if [[ -n "${DANA_INPUT_MANIFEST:-}" ]]; then
  args+=(--input-manifest "${DANA_INPUT_MANIFEST}")
fi

has_resume=0
for arg in "$@"; do
  if [[ "${arg}" == "--resume" || "${arg}" == --resume=* ]]; then
    has_resume=1
    break
  fi
done

if [[ "${has_resume}" -eq 0 && -n "${DANA_IDEMPOTENCY_KEY:-}" ]]; then
  args+=(--idempotency-key "${DANA_IDEMPOTENCY_KEY}")
fi

if [[ -n "${DANA_SECRET_BINDING:-}" ]]; then
  args+=(--secret-file "${DANA_SECRET_BINDING}")
fi

if [[ -n "${DANA_DB_BINDING:-}" ]]; then
  args+=(--db "${DANA_DB_BINDING}")
fi

args+=("$@" "${DANA_JOB_FILE}")

if [[ -n "${DANA_USE_FNOX:-}" ]]; then
  exec fnox exec -- "${dana_bin}" "${args[@]}"
fi

exec "${dana_bin}" "${args[@]}"

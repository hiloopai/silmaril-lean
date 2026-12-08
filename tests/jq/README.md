# Pinned `jq` 1.8.1 Oracle Fixture & Coverage Suite

Repo-owned, reproducible differential oracle fixtures pinned to the official
[`jqlang/jq` `jq-1.8.1`](https://github.com/jqlang/jq/releases/tag/jq-1.8.1) release.

> **Important scope & conformance boundary:**
> - **Claims are unverified until Lean diff:** All Lean profile and matrix counts
>   carry `"verification_status": "unverified_until_lean_diff"` until an actual
>   Lean runner executes `oracle.py diff` against these fixtures.
> - **Not a conformance proof:** Even after passing Lean diff, passing cases in
>   this suite is differential oracle evidence against pinned `jq-1.8.1` fixtures
>   only. It does **not** by itself claim or prove full `jq` CLI or query-language
>   conformance. Formal CLI, codec, and bridge laws live in `Silmaril.Cli.Jq`
>   (#9649, #9660, #9667, #9673, #9679), `Silmaril.Formats.Jq` (draft #9676), and
>   `Silmaril.Apps.Jq` (draft #9690).

## Pinned Upstream Provenance

- **Upstream repository / tag**: `jqlang/jq` @ `jq-1.8.1`
- **`jq --version`**: `jq-1.8.1`
- **Verified generator binary**: `jq-linux-amd64`
  - **SHA-256** (matches GitHub release digest and `sha256sum.txt`):
    `020468de7539ce70ef1bceaf7cde2e8c4f2ca6c3afb84642aabc5c97d9fc2a0d`
  - **GitHub Artifact Attestation**: verified via
    `gh attestation verify jq-linux-amd64 -R jqlang/jq`
    (signer: `https://github.com/jqlang/jq/.github/workflows/ci.yml@refs/tags/jq-1.8.1`)
- **Source tarball (`jq-1.8.1.tar.gz`) SHA-256**:
  `2be64e7129cecb11d5906290eba10af694fb9e3e7f9fc208a311dc33ca837eb0`

No upstream binaries, tarballs, or external corpora are committed or downloaded
in normal CI.

## Directory Layout

| Path | Role |
| --- | --- |
| `case_specs.py` | Compact declarative specification of all query and CLI test cases plus Lean claim metadata. |
| `fixtures/query.jsonl` | Pinned `jq-1.8.1` oracle observables (`exit_code`, `stdout`, `stderr`, `stderr_class`) for query-language semantics. |
| `fixtures/cli.jsonl` | Pinned `jq-1.8.1` oracle observables for CLI option scanning, input/output modes, `--seq`, `-e`, bindings/files, `--stream`, and env/color handling. |
| `manifest.json` | Pinned upstream provenance, official release checksums, fixture SHA-256s, and profile counts. |
| `coverage-matrix.md` | Generated family-by-family coverage and gap matrix across `query` and `cli` suites. |
| `oracle.py` | Zero-dependency Python 3 stdlib CLI: `verify-fixtures`, `verify-oracle`, `generate`, `select`, and `diff`. |
| `DiffDriver.lean` | Thin Lean runner (`lake env lean --run tests/jq/DiffDriver.lean`) wired to `Silmaril.Apps.Jq.exec` and `JsonCodec.identityBackend` / `identityStreamBackend`. |
| `test_oracle.py` | Offline `unittest` suite exercising fixture integrity, profile selectors, and the differential bridge protocol. |

## Running Offline Checks (Normal CI — No `jq` Required)

```sh
python3 tests/jq/oracle.py verify-fixtures
python3 -m unittest discover -s tests/jq -v
```

## Selecting Cases by Execution Tier (Unverified Until Lean Diff)

Use `oracle.py select` to separate **codec-only** CLI cases (runnable today on
`JsonCodec` alone) from **pure query-core** and **full end-to-end (`Apps.Jq`)**
cases:

```sh
# Codec-only CLI cases runnable on Silmaril.Cli.Jq.JsonCodec.identityBackend alone
# (filter '.' or early-exit flags; includes --seq #9673 and --stream/--stream-errors #9679)
python3 tests/jq/oracle.py select --profile lean-cli-codec-identity --format summary

# Codec-only CLI cases runnable on JsonCodec.identityStreamBackend (+ -n inputs / -n -R inputs)
python3 tests/jq/oracle.py select --profile lean-cli-codec-stream-identity --format ids

# Pure query-suite cases claimed by Silmaril.Formats.Jq core (draft #9676)
python3 tests/jq/oracle.py select --profile lean-query-core --format bridge

# Full end-to-end cases runnable via Silmaril.Apps.Jq (PR #9690 stacked on #9676)
python3 tests/jq/oracle.py select --profile lean-e2e-apps-jq --format summary

# Intentional divergences and explicitly deferred/unsupported/parameterized upstream features
python3 tests/jq/oracle.py select --profile upstream-divergent --format ids
python3 tests/jq/oracle.py select --profile upstream-unsupported --format ids
```

## Re-verifying or Regenerating Against Pinned `jq-1.8.1`

Download the official `jq-1.8.1` binary into `/tmp` (never into the repo),
verify its checksum/attestation, and run:

```sh
python3 tests/jq/oracle.py verify-oracle \
  --jq /tmp/jq-linux-amd64 \
  --expected-sha256 020468de7539ce70ef1bceaf7cde2e8c4f2ca6c3afb84642aabc5c97d9fc2a0d
```

To regenerate `fixtures/*.jsonl`, `manifest.json`, and `coverage-matrix.md`
after editing `case_specs.py`:

```sh
python3 tests/jq/oracle.py generate \
  --jq /tmp/jq-linux-amd64 \
  --expected-sha256 020468de7539ce70ef1bceaf7cde2e8c4f2ca6c3afb84642aabc5c97d9fc2a0d \
  --write
```

## Thin Lean CLI / Query Runner Protocol (`silmaril.jq.diff.{req,res}.v1`)

`oracle.py diff` defines a thin, line-delimited JSONL bridge over stdin/stdout
coordinated with `Silmaril.Apps.Jq` (PR #9690, stacked on #9676) and
`Silmaril.Cli.Jq.JsonCodec` (#9667, #9673, #9679):

```sh
# Build the Apps.Jq bridge
lake build --wfail +Silmaril.Apps.Jq.Defs

# End-to-end bridged runner (Silmaril.Apps.Jq.exec) with structured JSON report
python3 tests/jq/oracle.py diff \
  --profile lean-e2e-apps-jq \
  --stderr-mode class \
  --report-json /tmp/jq-e2e-report.json \
  --runner lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/jq/DiffDriver.lean e2e

# Codec-only runners (JsonCodec.identityBackend / identityStreamBackend)
python3 tests/jq/oracle.py diff \
  --profile lean-cli-codec-identity \
  --stderr-mode class \
  --runner lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/jq/DiffDriver.lean codec-identity

python3 tests/jq/oracle.py diff \
  --profile lean-cli-codec-stream-identity \
  --stderr-mode class \
  --runner lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/jq/DiffDriver.lean codec-stream-identity
```

### Request Envelope (`silmaril.jq.diff.req.v1`, one JSON object per line on runner `stdin`)

```json
{
  "schema": "silmaril.jq.diff.req.v1",
  "id": "q.id.object",
  "suite": "query",
  "argv": ["-c", "."],
  "stdin_b64": "eyJhIjoxLCJiIjp0cnVlfQo=",
  "env": {},
  "files_b64": {},
  "query": {
    "filter": ".",
    "input_json": "{\"a\":1,\"b\":true}",
    "env": {}
  }
}
```

- **CLI / E2E Lean runners (`Silmaril.Apps.Jq.exec` or `Silmaril.Cli.Jq.exec identityBackend`)**:
  - `argv` → `Input.args : List String`
  - `stdin_b64` → `Input.stdin : Bytes` (base64 decoded)
  - `env` → `Input.env : List (String × String)`
  - `files_b64` → virtual `Input.fs : Fs` with a root `PathConv` mapping each relative path key
  - Run under `TtyCtx.pipes` (non-interactive pipes).
  - Return `Outcome.exit`, `Outcome.stdout` (`stdout_b64`), and `Outcome.stderr` (`stderr_b64`).
- **Query-only Lean runners (`Silmaril.Formats.Jq.run`)**:
  - Read `query.filter`, `query.input_json`, and `query.env` directly (present for `query` suite cases, `null` for `cli` suite cases).
  - Map `ParseError` → `exit_code = 3`, `EvalError` → `exit_code = 5`, `none` → `exit_code = 0`, and emit compact JSON lines on `stdout_b64`.

### Response Envelope (`silmaril.jq.diff.res.v1`, one JSON object per line on runner `stdout`)

```json
{
  "schema": "silmaril.jq.diff.res.v1",
  "id": "q.id.object",
  "exit_code": 0,
  "stdout_b64": "eyJhIjoxLCJiIjp0cnVlfQo=",
  "stderr_b64": "",
  "stderr_class": "none",
  "status": "ok"
}
```

- `stdout_utf8` / `stderr_utf8` may be emitted instead of `stdout_b64` / `stderr_b64`.
- `status`: `"ok"` (compare against oracle) or `"unsupported"` (counted separately).
- `--stderr-mode`:
  - `class` (default): checks exact `exit_code`, exact `stdout` bytes (except
    `--stream-errors` cases tagged `stdout_compare: "stream_errors_shape"`, where
    normal events must match JSON-exactly and `[errMsg, path]` error events must
    match exact `path` with a non-empty string `errMsg`), `stderr_nonempty`, and
    optional `stderr_class` (`none`, `warning`, `usage_error`, `io_error`,
    `compile_error`, `parse_error`, `runtime_error`), avoiding coupling to
    upstream C diagnostic phrasing.
  - `exact`: requires exact byte-for-byte `stdout` and `stderr` match (after `<WORKDIR>` normalization).
  - `ignore`: ignores `stderr`.

# Pinned `jq` 1.8.1 Oracle Fixture & Coverage Suite

Repo-owned, reproducible differential oracle fixtures pinned to the official
[`jqlang/jq` `jq-1.8.1`](https://github.com/jqlang/jq/releases/tag/jq-1.8.1) release.

> **Important scope & conformance boundary:** Passing cases in this suite is
> differential oracle evidence against pinned `jq-1.8.1` fixtures only. It does
> **not** by itself claim or prove full `jq` CLI or query-language conformance.
> Formal CLI and codec laws live in `Silmaril.Cli.Jq` (#9649, #9660, #9667,
> #9673) and `Silmaril.Formats.Jq` (draft #9676).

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
| `test_oracle.py` | Offline `unittest` suite exercising fixture integrity, profile selectors, and the differential bridge protocol. |

## Running Offline Checks (Normal CI — No `jq` Required)

```sh
python3 tests/jq/oracle.py verify-fixtures
python3 -m unittest discover -s tests/jq -v
```

## Selecting Cases Claimed by Lean

Use `oracle.py select` to filter fixtures by Lean claim profile, suite, or family:

```sh
# Cases claimed by Silmaril.Formats.Jq core (draft #9676)
python3 tests/jq/oracle.py select --profile lean-query-core --format summary
python3 tests/jq/oracle.py select --profile lean-query-core --format bridge

# CLI cases claimed by Silmaril.Cli.Jq + JsonCodec (#9649, #9660, #9667, #9673)
python3 tests/jq/oracle.py select --profile lean-cli-jsoncodec --format ids

# Combined claimed surface (CLI + query core)
python3 tests/jq/oracle.py select --profile lean-cli-and-query-core --format summary

# Intentional divergences and explicitly deferred upstream features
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

## Lean Differential Execution Bridge Contract

`oracle.py diff` defines a simple, language-agnostic JSONL bridge so a future
Lean executable driver (for `Silmaril.Formats.Jq`, `Silmaril.Cli.Jq`, or both)
can be differentially tested against the pinned `jq-1.8.1` fixtures without
modifying this harness:

```sh
python3 tests/jq/oracle.py diff \
  --profile lean-query-core \
  --stderr-mode class \
  --runner lake exe jq-diff-driver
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

- Query-only Lean drivers (`Silmaril.Formats.Jq`) can read `query.filter`,
  `query.input_json`, and `query.env` directly.
- Full CLI Lean drivers (`Silmaril.Cli.Jq.exec` + `JsonCodec.mkBackend`) read
  `argv`, `stdin_b64`, `env`, and the virtual file map `files_b64`.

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
  - `class` (default): checks exact `exit_code`, exact `stdout` bytes, `stderr_nonempty`,
    and optional `stderr_class` (`none`, `warning`, `usage_error`, `io_error`,
    `compile_error`, `parse_error`, `runtime_error`), avoiding coupling to upstream C
    diagnostic phrasing.
  - `exact`: requires exact byte-for-byte `stderr` match (after `<WORKDIR>` normalization).
  - `ignore`: ignores `stderr`.

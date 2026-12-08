# `jq` 1.8.1 Oracle Coverage Matrix

Generated from `tests/jq/fixtures/query.jsonl` and `tests/jq/fixtures/cli.jsonl`
(pinned to official `jqlang/jq` tag `jq-1.8.1`).

> **Verification status: `unverified_until_lean_diff`.**
> All Lean claim counts below are **unverified target classifications** until an
> actual Lean runner executes `tests/jq/oracle.py diff` against these fixtures.
> Even after passing Lean diff, oracle fixtures provide differential evidence
> against pinned `jq-1.8.1` cases only—not a formal proof of full CLI or language
> conformance. Formal laws live in `Silmaril.Cli.Jq` (#9649, #9660, #9667, #9673,
> #9679), `Silmaril.Formats.Jq` (draft #9676), and `Silmaril.Apps.Jq` (draft #9690).

## Selection Profile Totals (Unverified Until Lean Diff)

| Profile | Count | Status | Meaning |
| --- | ---: | --- | --- |
| `lean-cli-codec-identity` | 53 | `unverified` | Codec-only CLI cases runnable on Silmaril.Cli.Jq.JsonCodec.identityBackend alone (filter '.' or early-exit flags; includes --seq #9673 and --stream/--stream-errors #9679; UNVERIFIED until Lean diff). |
| `lean-cli-codec-stream-identity` | 55 | `unverified` | Codec-only CLI cases runnable on Silmaril.Cli.Jq.JsonCodec.identityStreamBackend alone (identityBackend + -n inputs / -n -R inputs; UNVERIFIED until Lean diff). |
| `lean-query-core` | 70 | `unverified` | Pure query-suite cases claimed by Silmaril.Formats.Jq core (draft #9676; UNVERIFIED until Lean diff). |
| `lean-e2e-apps-jq` | 134 | `unverified` | End-to-end cases requiring Silmaril.Apps.Jq (PR #9690 stacked on #9676: Cli.Jq + JsonCodec + Formats.Jq; excludes input/inputs, halt, custom validateJqColors, divergences, and unsupported features; UNVERIFIED until Lean diff). |
| `upstream-divergent` | 6 | `unverified` | Cases where Lean intentionally diverges from upstream jq 1.8.1 (exact decimal, non-streaming sorted keys / duplicate keys, strict UTF-8 in -R). |
| `upstream-unsupported` | 17 | `unverified` | Cases exercising upstream jq 1.8.1 features explicitly deferred/unsupported/parameterized in Lean. |
| `all` | 157 | `pinned-oracle` | All query and CLI fixture cases. |

## Query Suite (`fixtures/query.jsonl`)

| Family | Cases | Codec-only (`id`) | Codec-only (`stream-id`) | E2E (`Apps.Jq`, unverified) | Diverges | Unsupported / Param | Notes / Gaps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `arithmetic` | 5 | 0 | 0 | 5 | 0 | 0 | Claimed (unverified until Lean diff). |
| `builtins_core` | 8 | 0 | 0 | 8 | 0 | 0 | Claimed (unverified until Lean diff). |
| `comparisons` | 4 | 0 | 0 | 4 | 0 | 0 | Claimed (unverified until Lean diff). |
| `constructors` | 8 | 0 | 0 | 8 | 0 | 0 | Claimed (unverified until Lean diff). |
| `control_flow` | 8 | 0 | 0 | 8 | 0 | 0 | Claimed (unverified until Lean diff). |
| `error_handling` | 8 | 0 | 0 | 8 | 0 | 0 | Claimed (unverified until Lean diff). |
| `identity_indexing` | 21 | 0 | 0 | 21 | 0 | 0 | Claimed (unverified until Lean diff). |
| `key_order_dup` | 2 | 0 | 0 | 0 | 2 | 0 | Lean.Json.obj sorts keys in Ord String tree order; Json.Tree.Rfc preserves insertion order.; Lean.Json.parse rejects duplicate object keys (exit 5) instead of jq 1.8.1 last-wins. |
| `literals_escapes` | 2 | 0 | 0 | 2 | 0 | 0 | Claimed (unverified until Lean diff). |
| `numbers_ieee754` | 2 | 0 | 0 | 0 | 2 | 0 | jq 1.8.1 binary64 yields 0.30000000000000004; Formats.Jq exact decimal yields 0.3.; jq 1.8.1 uses IEEE-754 binary64 for arithmetic; Formats.Jq Num and Lean.JsonNumber use exact decimal. |
| `pipe_comma_precedence` | 4 | 0 | 0 | 4 | 0 | 0 | Claimed (unverified until Lean diff). |
| `unsupported_query` | 9 | 0 | 0 | 0 | 0 | 9 | @format strings are deferred in Formats.Jq core slice.; Division (/) is deferred in Formats.Jq core slice.; Modulo (%) is deferred in Formats.Jq core slice.; Recursive descent (..) is deferred in Formats.Jq core slice.; String interpolation is deferred in Formats.Jq core slice.; Update/assignment operators are deferred in Formats.Jq core slice.; as binding/destructuring is deferred in Formats.Jq core slice.; def is explicitly rejected with ParseError.unsupported in Formats.Jq core slice.; reduce is deferred in Formats.Jq core slice. |
| `variables` | 2 | 0 | 0 | 2 | 0 | 0 | Claimed (unverified until Lean diff). |

## CLI Suite (`fixtures/cli.jsonl`)

| Family | Cases | Codec-only (`id`) | Codec-only (`stream-id`) | E2E (`Apps.Jq`, unverified) | Diverges | Unsupported / Param | Notes / Gaps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `cli_argv_options` | 8 | 7 | 0 | 8 | 0 | 0 | Claimed (unverified until Lean diff). |
| `cli_bindings_files` | 9 | 2 | 0 | 9 | 0 | 0 | Claimed (unverified until Lean diff). |
| `cli_color_env` | 5 | 2 | 0 | 2 | 0 | 3 | ANSI color escapes are not emitted by JsonCodec.; QueryEngine.validateJqColors defaults to fun _ => true; custom validator needed for stderr warning. |
| `cli_exit_status` | 11 | 6 | 0 | 9 | 0 | 2 | halt/halt_error builtins are deferred in Formats.Jq core slice. |
| `cli_input_modes` | 11 | 10 | 0 | 10 | 1 | 0 | JsonCodec uses strict String.fromUTF8? and fails instead of U+FFFD replacement. |
| `cli_output_modes` | 15 | 14 | 0 | 14 | 1 | 0 | Lean.Json.obj stores keys in sorted Ord String order regardless of -S. |
| `cli_seq_rfc7464` | 5 | 5 | 0 | 5 | 0 | 0 | Claimed (unverified until Lean diff). |
| `cli_stream_pull` | 10 | 7 | 2 | 7 | 0 | 3 | input builtin is deferred in Formats.Jq and not in identityStreamEngine.; inputs builtin is deferred in Formats.Jq / Apps.Jq (supported in JsonCodec.identityStreamBackend). |

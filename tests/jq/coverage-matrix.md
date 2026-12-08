# `jq` 1.8.1 Oracle Coverage Matrix

Generated from `tests/jq/fixtures/query.jsonl` and `tests/jq/fixtures/cli.jsonl`
(pinned to official `jqlang/jq` tag `jq-1.8.1`).

> **Verification status: `verified_against_lean_diff`.**
> Claimed profiles below are verified in CI via `tests/jq/DiffDriver.lean`
> (`jq 1.8.1 oracle differential checks` / `oracle.py diff --stderr-mode class`).
> Oracle fixtures provide differential evidence against pinned `jq-1.8.1` cases
> only—not a formal proof of full CLI or language conformance. Formal laws live
> in `Silmaril.Cli.Jq` (#9649, #9660, #9667, #9673, #9679), `Silmaril.Formats.Jq`
> (#9676, #9736, #9744, #9757, #9836, #9848, #9865, #9879, #9885, #9909, #9930), and `Silmaril.Apps.Jq` (#9690, #9944, #9968).

## Selection Profile Totals

| Profile | Count | Status | Meaning |
| --- | ---: | --- | --- |
| `lean-cli-codec-identity` | 53 | `verified-lean-diff` | Codec-only CLI cases runnable on Silmaril.Cli.Jq.JsonCodec.identityBackend alone (filter '.' or early-exit flags; includes --seq #9673 and --stream/--stream-errors #9679). |
| `lean-cli-codec-stream-identity` | 55 | `verified-lean-diff` | Codec-only CLI cases runnable on Silmaril.Cli.Jq.JsonCodec.identityStreamBackend alone (identityBackend + -n inputs / -n -R inputs). |
| `lean-query-core` | 138 | `verified-lean-diff` | Pure query-suite cases claimed by Silmaril.Formats.Jq (#9676, #9736, #9744, limited scoped def #9757, paths/updates #9836, bounded recursive descent #9848, interpolation/formats #9865, div/mod/split #9879, label/break #9885, slice paths #9909). |
| `lean-e2e-apps-jq` | 217 | `verified-lean-diff` | End-to-end cases runnable via Silmaril.Apps.Jq (#9690, stream wiring #9944, -n mayPullStream gate #9968: Cli.Jq + JsonCodec + Formats.Jq + Formats.Jq.Stream #9930; excludes halt, custom validateJqColors, bounded-fuel/depth/strict-UTF8/unbound-break/conservative-mayPullStream/numeric/key divergences, and unsupported features). |
| `upstream-divergent` | 18 | `tracked-gap` | Cases where Lean intentionally diverges from upstream jq 1.8.1 (bounded def/recurse call fuel := 64, .. container depth := 256, unbound break runtime vs compile error, conservative -n mayPullStream & non-piped inputs tracking, exact decimal / 16-digit div truncation / arbitrary-precision mod, non-streaming sorted keys / duplicate keys, strict UTF-8 in -R/@base64d). |
| `upstream-unsupported` | 7 | `tracked-gap` | Cases exercising upstream jq 1.8.1 features explicitly deferred/unsupported/parameterized in Lean. |
| `all` | 242 | `pinned-oracle` | All query and CLI fixture cases. |

## Query Suite (`fixtures/query.jsonl`)

| Family | Cases | Codec-only (`id`) | Codec-only (`stream-id`) | E2E (`Apps.Jq`) | Diverges | Unsupported / Param | Notes / Gaps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `arithmetic` | 12 | 0 | 0 | 12 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `builtins_core` | 8 | 0 | 0 | 8 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `comparisons` | 4 | 0 | 0 | 4 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `constructors` | 8 | 0 | 0 | 8 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `control_flow` | 15 | 0 | 0 | 14 | 1 | 0 | Unbound break $missing is reported as a runtime EvalError.breakLabel (exit 5) in Formats.Jq rather than a compile-time error (exit 3) in jq 1.8.1. |
| `def_scoped` | 7 | 0 | 0 | 6 | 1 | 0 | Scoped def uses bounded call-depth fuel (defaultCallFuel := 64) for total evaluation; depth > 64 returns EvalError.callDepthExceeded instead of upstream jq 1.8.1 recursion. |
| `error_handling` | 8 | 0 | 0 | 8 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `identity_indexing` | 21 | 0 | 0 | 21 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `interp_formats` | 15 | 0 | 0 | 12 | 3 | 0 | @base64d uses strict String.fromUTF8? in Formats.Jq instead of jq 1.8.1 U+FFFD replacement.; @json on Lean.Json carrier emits Ord String sorted keys instead of jq 1.8.1 insertion order.; @json renders Formats.Jq Num exact decimal ("0.3") instead of jq 1.8.1 binary64 ("0.30000000000000004"). |
| `key_order_dup` | 2 | 0 | 0 | 0 | 2 | 0 | Lean.Json.obj sorts keys in Ord String tree order; Json.Tree.Rfc preserves insertion order.; Lean.Json.parse rejects duplicate object keys (exit 5) instead of jq 1.8.1 last-wins. |
| `literals_escapes` | 2 | 0 | 0 | 2 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `numbers_ieee754` | 4 | 0 | 0 | 0 | 4 | 0 | Formats.Jq Num.div? truncates non-terminating decimals at defaultDivPrecision := 16 (0.1428571428571428) instead of jq 1.8.1 binary64 rounding (0.14285714285714285).; Formats.Jq Num.mod? uses arbitrary-precision Int (10^20 - 1 mod 7 = 1) instead of jq 1.8.1 int64 saturation (INT64_MAX mod 7 = 0).; jq 1.8.1 binary64 yields 0.30000000000000004; Formats.Jq exact decimal yields 0.3.; jq 1.8.1 uses IEEE-754 binary64 for arithmetic; Formats.Jq Num and Lean.JsonNumber use exact decimal. |
| `paths_updates` | 25 | 0 | 0 | 24 | 1 | 0 | Lean.Json.obj stores keys in Ord String sorted order ({"end":3,"start":1}) instead of jq 1.8.1 insertion order ({"start":1,"end":3}). |
| `pipe_comma_precedence` | 4 | 0 | 0 | 4 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `recursive_descent` | 9 | 0 | 0 | 7 | 2 | 0 | .. / recurse container DFS is bounded by defaultValueDepth := 256 for total evaluation; deeper leaves are not visited.; recurse(f)/recurse(f; cond) is bounded by defaultCallFuel := 64 for total evaluation; exceeding fuel returns EvalError.callDepthExceeded. |
| `unsupported_query` | 2 | 0 | 0 | 0 | 0 | 2 | $__loc__ is explicitly rejected with ParseError.unsupported in Formats.Jq.; module/import/include are explicitly rejected with ParseError.unsupported in Formats.Jq. |
| `variables` | 8 | 0 | 0 | 8 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |

## CLI Suite (`fixtures/cli.jsonl`)

| Family | Cases | Codec-only (`id`) | Codec-only (`stream-id`) | E2E (`Apps.Jq`) | Diverges | Unsupported / Param | Notes / Gaps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `cli_argv_options` | 8 | 7 | 0 | 8 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `cli_bindings_files` | 9 | 2 | 0 | 9 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `cli_color_env` | 5 | 2 | 0 | 2 | 0 | 3 | ANSI color escapes are not emitted by JsonCodec.; QueryEngine.validateJqColors defaults to fun _ => true; custom validator needed for stderr warning. |
| `cli_exit_status` | 11 | 6 | 0 | 9 | 0 | 2 | halt/halt_error builtins are deferred in Formats.Jq core slice. |
| `cli_input_modes` | 11 | 10 | 0 | 10 | 1 | 0 | JsonCodec uses strict String.fromUTF8? and fails instead of U+FFFD replacement. |
| `cli_output_modes` | 15 | 14 | 0 | 14 | 1 | 0 | Lean.Json.obj stores keys in sorted Ord String order regardless of -S. |
| `cli_seq_rfc7464` | 5 | 5 | 0 | 5 | 0 | 0 | Verified via Lean diff (DiffDriver.lean). |
| `cli_stream_pull` | 24 | 7 | 2 | 22 | 2 | 0 | Apps.Jq mayPullStream is conservatively syntactic, so a dead-branch input/inputs mention under -n still eagerly opens input files (exit 2).; Formats.Jq.Stream pulls inputs eagerly inside non-piped subexpressions like first(inputs), hitting the subsequent parse error instead of stopping after the first item. |

# `jq` 1.8.1 Oracle Coverage Matrix

Generated from `tests/jq/fixtures/query.jsonl` and `tests/jq/fixtures/cli.jsonl`
(pinned to official `jqlang/jq` tag `jq-1.8.1`).

> **Scope & conformance note:** Passing cases in this matrix provides differential
> oracle evidence against pinned `jq-1.8.1` fixtures only. It does **not** by itself
> establish full `jq` CLI or language conformance; formal laws live in
> `Silmaril.Cli.Jq` (#9649, #9660, #9667, #9673) and `Silmaril.Formats.Jq` (draft #9676).

## Selection Profile Totals

| Profile | Count | Meaning |
| --- | ---: | --- |
| `lean-query-core` | 70 | Cases claimed by Silmaril.Formats.Jq core query language (PR #9676). |
| `lean-cli-jsoncodec` | 64 | CLI cases claimed by Silmaril.Cli.Jq + JsonCodec (#9649, #9660, #9667, #9673). |
| `lean-cli-and-query-core` | 129 | All cases claimed by both CLI/JsonCodec and Formats.Jq core. |
| `upstream-divergent` | 6 | Cases where Lean intentionally diverges from upstream jq 1.8.1 (exact decimal, sorted keys, strict UTF-8, duplicate keys). |
| `upstream-unsupported` | 18 | Cases exercising upstream jq 1.8.1 features explicitly deferred/unsupported in Lean. |
| `all` | 153 | All query and CLI fixture cases. |

## Query Suite (`fixtures/query.jsonl`)

| Family | Cases | `query_core` claimed | `cli_jsoncodec` claimed | Diverges | Unsupported | Notes / Gaps |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `arithmetic` | 5 | 5 | 5 | 0 | 0 | Aligned with Lean claim surface. |
| `builtins_core` | 8 | 8 | 8 | 0 | 0 | Aligned with Lean claim surface. |
| `comparisons` | 4 | 4 | 4 | 0 | 0 | Aligned with Lean claim surface. |
| `constructors` | 8 | 8 | 8 | 0 | 0 | Aligned with Lean claim surface. |
| `control_flow` | 8 | 8 | 8 | 0 | 0 | Aligned with Lean claim surface. |
| `error_handling` | 8 | 8 | 8 | 0 | 0 | Aligned with Lean claim surface. |
| `identity_indexing` | 21 | 21 | 21 | 0 | 0 | Aligned with Lean claim surface. |
| `key_order_dup` | 2 | 0 | 0 | 2 | 0 | Lean.Json.obj sorts keys in Ord String tree order; Json.Tree.Rfc preserves insertion order.; Lean.Json.parse rejects duplicate object keys (exit 5) instead of jq 1.8.1 last-wins. |
| `literals_escapes` | 2 | 2 | 2 | 0 | 0 | Aligned with Lean claim surface. |
| `numbers_ieee754` | 2 | 0 | 0 | 2 | 0 | jq 1.8.1 binary64 yields 0.30000000000000004; Formats.Jq exact decimal yields 0.3.; jq 1.8.1 uses IEEE-754 binary64 for arithmetic; Formats.Jq Num and Lean.JsonNumber use exact decimal. |
| `pipe_comma_precedence` | 4 | 4 | 4 | 0 | 0 | Aligned with Lean claim surface. |
| `unsupported_query` | 9 | 0 | 9 | 0 | 9 | @format strings are deferred in Formats.Jq core slice.; Division (/) is deferred in Formats.Jq core slice.; Modulo (%) is deferred in Formats.Jq core slice.; Recursive descent (..) is deferred in Formats.Jq core slice.; String interpolation is deferred in Formats.Jq core slice.; Update/assignment operators are deferred in Formats.Jq core slice.; as binding/destructuring is deferred in Formats.Jq core slice.; def is explicitly rejected with ParseError.unsupported in Formats.Jq core slice.; reduce is deferred in Formats.Jq core slice. |
| `variables` | 2 | 2 | 2 | 0 | 0 | Aligned with Lean claim surface. |

## CLI Suite (`fixtures/cli.jsonl`)

| Family | Cases | `query_core` claimed | `cli_jsoncodec` claimed | Diverges | Unsupported | Notes / Gaps |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `cli_argv_options` | 8 | 4 | 8 | 0 | 0 | Aligned with Lean claim surface. |
| `cli_bindings_files` | 9 | 9 | 9 | 0 | 0 | Aligned with Lean claim surface. |
| `cli_color_env` | 5 | 5 | 3 | 0 | 2 | ANSI color escapes are not emitted by JsonCodec. |
| `cli_exit_status` | 11 | 9 | 11 | 0 | 2 | halt/halt_error builtins are deferred in Formats.Jq core slice. |
| `cli_input_modes` | 11 | 11 | 10 | 1 | 0 | JsonCodec uses strict String.fromUTF8? and fails instead of U+FFFD replacement. |
| `cli_output_modes` | 15 | 15 | 14 | 1 | 0 | Lean.Json.obj stores keys in sorted Ord String order regardless of -S. |
| `cli_seq_rfc7464` | 5 | 5 | 5 | 0 | 0 | Aligned with Lean claim surface. |
| `cli_stream_pull` | 6 | 3 | 4 | 0 | 5 | --stream is explicitly rejected by JsonCodec.readJsonInputs.; --stream-errors is explicitly rejected by JsonCodec.readJsonInputs.; input builtin is deferred in Formats.Jq core slice.; inputs builtin is deferred in Formats.Jq core slice (supported in JsonCodec.identityStreamEngine). |

# Categories of JSON Variants, Formats, and Relational Interpreters

This guide explains how Silmaril organizes JSON AST variants, wire formats, and
byte-level path-query interpreters using:

- [`Silmaril.Formats.JsonQuery.Category.Thms`](../../../Silmaril/Formats/JsonQuery/Category/Thms.lean) —
  categories `JsonVariant Q O` and `JsonFormat Q O`, forgetful functors, and induced
  byte-level query commutation (`JsonFormat.Hom.interpret_onBytes`, `query_onBytes`).
- [`Silmaril.Formats.JsonQuery.Interpreter.Thms`](../../../Silmaril/Formats/JsonQuery/Interpreter/Thms.lean) —
  complete lattice `RelInterp B Q O := B → Q → O → Prop`, partial deterministic interpreters
  `PartialInterp B Q O`, order-reflecting graph embedding `PartialInterp.graphEmb`,
  meets, compatible joins, and conflict laws.
- [`Silmaril.Formats.JsonQuery.JqPathSupport.Thms`](../../../Silmaril/Formats/JsonQuery/JqPathSupport/Thms.lean) —
  static finite-support `jq` fragment `Prog` (schedule vs. `Finset` support, joint observation
  evaluation `Prog.outputs`, factorization through `Prog.support`, and functorial lifting
  `liftVariantFunctor` / `liftFormatFunctor`).
- [`Silmaril.Formats.JsonQuery.Adapters.Thms`](../../../Silmaril/Formats/JsonQuery/Adapters/Thms.lean) —
  concrete checked adapters for **RFC 8259 JSON text** (`JsonWire.parse?`) and **strict
  SQLite 3.54.1 JSONB** (`Jsonb.decodeJsonbToRfcTree?`), a joint observation model
  (`PathObs` / `ByteObs`), restricted-carrier and unconditional format morphisms,
  `formatToPartial` / `formatToRel` lattice embeddings, and lifted finite-support `jq`
  cross-format commutation.
- [`Silmaril.Formats.JsonQuery.Adapters.Examples`](../../../Silmaril/Formats/JsonQuery/Adapters/Examples.lean) —
  compiled, kernel-checked examples for every diagram and separation law below.

```sh
lake build --wfail \
  +Silmaril.Formats.JsonQuery.Category.Examples \
  +Silmaril.Formats.JsonQuery.Interpreter.Examples \
  +Silmaril.Formats.JsonQuery.JqPathSupport.Examples \
  +Silmaril.Formats.JsonQuery.Adapters.Examples
```

## 1. Architecture overview

Fix a path-query type `Q` (here `JsonPathProfile.ReadPath` or `Sqlite.JsonPath.Path`)
and an observation type `O` (here `WirePathObs := PathObs WireAst`).

```text
                    Category of JSON Variants               Category of JSON Formats
                    ─────────────────────────               ────────────────────────
  Object:           X = (Ast, denote : Ast → Q → O)         F = (Bytes, variant, decode : Bytes → Option Ast)

  Morphism:         onAst : X.Ast → Y.Ast                   onBytes : F.Bytes → G.Bytes
                    Y.denote (onAst a) q = X.denote a q     onVariant : F.variant ⟶ G.variant
                                                            G.decode (onBytes b) = (F.decode b).map onVariant.onAst

  Induced semantics:
                    JsonVariant Q O  ≌  Over (Q → O)        F.query : F.Bytes → Q → Option O
                                                            formatGraph F : F.Bytes → Q → O → Prop
                                                            formatGraph G (f.onBytes b) q o ↔ formatGraph F b q o
```

Every `JsonFormat Q O` induces:
1. A partial deterministic byte-level interpreter
   `formatToPartial F : Interpreter.PartialInterp F.Bytes Q O` (`PartialInterp.of F.query`),
   where `none` = decode failure and `some o` = decoded document with query observation `o`.
2. A functional relational interpreter in the complete lattice
   `Interpreter.RelInterp F.Bytes Q O := F.Bytes → Q → O → Prop`, given by
   `formatToRel F := (formatToPartial F).graph` (`formatToRel_functional`).
   By `formatToRel_iff`, `formatToRel F b q o ↔ ∃ a, F.decode b = some a ∧ F.variant.denote a q = o`,
   and by `formatToRel_onBytes`, every format morphism `f : F ⟶ G` commutes with `formatToRel`.

## 2. Joint observation model (four-way separation)

At the byte level, `ByteObs WireAst` (isomorphic to `Option WirePathObs` via
`ByteObs.ofOption` / `ByteObs.toOption`) keeps four distinct outcomes strictly separate:

| Outcome | `Option WirePathObs` | `ByteObs WireAst` | Meaning |
| --- | --- | --- | --- |
| Decoder failure | `none` | `.decodeFailed` | Malformed RFC 8259 JSON, malformed JSONB, or out-of-domain JSONB (e.g. JSON5 `int5`/`float5`/`text5`) |
| Path miss | `some .missing` | `.ok .missing` | Valid document; requested key or index is absent |
| Present JSON `null` | `some (.found (.scalar none))` | `.ok (.found (.scalar none))` | Valid document; path resolves to JSON `null` |
| Lookup error | `some (.lookupError e)` | `.ok (.lookupError e)` | Valid document; strict singular lookup rejected (e.g. `LookupError.duplicateKey`) |

The separation theorems `byteObs_decodeFailed_ne_missing`, `byteObs_missing_ne_jsonNull`,
`byteObs_decodeFailed_ne_jsonNull`, `optionObs_none_ne_missing`, and
`optionObs_missing_ne_jsonNull` witness these inequalities, and
`Silmaril.Formats.JsonQuery.Adapters.Examples` checks all four cases on concrete byte vectors.

## 3. Concrete checked formats and honest domain bounds

Both concrete adapters share the wire AST `WireAst := JsonWire.Ast JsonWire.Decimal`
(which is losslessly isomorphic to `Json.Tree.Rfc` in `JsonVariant` via
`wireToRfcTreeVariantIso : wireReadPathVariant ≅ rfcTreeReadPathVariant`):

- **`rfcTextFormat`**: RFC 8259 JSON text bytes decoded by `JsonWire.parse?` (proved to
  accept exactly `JsonBytes.language .rfc8259`).
- **`strictJsonbFormat`**: SQLite 3.54.1 JSONB bytes decoded by
  `Sqlite.Jsonb.decode?` and projected into RFC 8259 trees by
  `Sqlite.Jsonb.Json.toJsonTree?` (rejecting JSON5 tags).

### Why there is no global morphism `rfcTextFormat ⟶ strictJsonbFormat`

RFC 8259 JSON text imposes no nesting-depth or `2^32`-byte payload limit, whereas
SQLite 3.54.1 JSONB enforces `depth ≤ Sqlite.Jsonb.maxDepth` (1000) and
`encodeList.length < 2^32` (`JsonbFits`). Claiming an unconditional global format
morphism `rfcTextFormat ⟶ strictJsonbFormat` would be false.

Instead, Silmaril proves three exact, honest morphisms and one conditional theorem:

```text
                                 boundedRfcTextIncl
        rfcTextFormat  <────────────────────────────────  boundedRfcTextFormat
              ▲                                                    │
              │ jsonbToRfcTextHom                                  │ boundedTextToJsonbHom
              │ (unconditional on all Bytes)                       │ (restricted carrier: JsonbFits)
              │                                                    ▼
              └───────────────────────────────────────────  strictJsonbFormat ──┐
                                                                   ▲            │ reencodeStrictJsonbHom
                                                                   └────────────┘ (unconditional)
```

| Arrow / theorem | Domain | What is proved |
| --- | --- | --- |
| `boundedRfcTextIncl : boundedRfcTextFormat ⟶ rfcTextFormat` | `BoundedRfcTextBytes` | Canonical `comapHom` inclusion into unrestricted RFC 8259 text |
| `boundedTextToJsonbHom : boundedRfcTextFormat ⟶ strictJsonbFormat` | `BoundedRfcTextBytes` | Exact decoding square (`decodeStrictJsonb_boundedTextToJsonb`) preserving both decode success (under `JsonbFits`) and decode failure |
| `jsonbToRfcTextHom : strictJsonbFormat ⟶ rfcTextFormat` | All `Bytes` | Unconditional decoding square (`decodeRfcText_jsonbToRfcText`) via `JsonWire.parse_encode` |
| `reencodeStrictJsonbHom : strictJsonbFormat ⟶ strictJsonbFormat` | All `Bytes` | Unconditional canonical JSONB header normalization (`decodeStrictJsonb_reencodeStrictJsonb`) via `Sqlite.Jsonb.decode_encode_idempotent` |
| `queryStrictJsonb_encode_eq_queryRfcText_encode` | `a : WireAst` with `JsonbFits a` | Conditional cross-format agreement between `JsonWire.encode a` and `encodeWireAstToStrictJsonb a` |
| `strictJsonbGraph_encode_iff_rfcTextGraph_encode` | `a : WireAst` with `JsonbFits a` | Relational-graph agreement across the two encodings |

## 4. Connecting finite-support `jq` programs across formats (scope and limits)

`Silmaril.Formats.JsonQuery.JqPathSupport` defines a static `jq` fragment `Prog`
(single path reads, literals, comma `p, q`, array collection `[p]`, and literal-keyed
object projection `{k₁: r₁, …}`) together with a functorial lift
`JqPathSupport.liftFormatFunctor : JsonFormat ReadPath Obs ⥤ JsonFormat Prog Out`.

Applying `JqPathSupport.liftFormatHom` to the checked RFC 8259 JSON text and strict
SQLite 3.54.1 JSONB format morphisms produces commuting cross-format `jq` diagrams:

```text
  BoundedRfcTextBytes ── boundedTextToJsonb ──> Bytes (strict JSONB) ── jsonbToRfcText ──> Bytes (RFC 8259)
          │                                            │                                           │
          │ liftFormat boundedRfcTextObsFormat         │ liftFormat strictJsonbObsFormat           │ liftFormat rfcTextObsFormat
          ▼                                            ▼                                           ▼
     Prog → Option Out  ═══════════════════════  Prog → Option Out  ═══════════════════════  Prog → Option Out
        (jq_boundedTextToJsonb_query)                                 (jq_jsonbToRfcText_query)
```

In addition:
- `jq_reencodeStrictJsonb_query` proves invariance under canonical JSONB header
  normalization (`reencodeStrictJsonb`), and `jq_boundedTextToJsonb_rel` lifts the
  agreement into `Interpreter.RelInterp`.
- `jq_eval_strictJsonb_eq_rfcText_of_allReach` and
  `jq_eval_rfcText_eq_strictJsonb_of_allReach` connect the cross-format lifted
  observations directly to `Jq.eval env P.toExpr doc` via
  `JqPathSupport.eval_toExpr_of_allReach` (alongside `JqPathSupport.outputs_congr_support`,
  `outputs_eq_outputsOn`, `outputs_eq_readAll`, `outputs_ok_iff_allReach`,
  `liftFormat_query`, and `jqOnWireBytes_of_query_ok`), under three explicit hypotheses:
  1. **Static fragment (`Prog`)**: single path read (`read`), literal (`lit`), comma
     (`comma`), array collection (`collect`), and literal-keyed object projection (`project`).
  2. **Every supported read reaches a value (`P.AllReach doc`)**: every path in `P.schedule`
     resolves to `.ok (some v)` — a present JSON `null` (`.ok (some (.scalar none))`) counts
     as a reached value (`JqPathSupport.readObs_null`).
  3. **Scalar-Unicode object keys (`AllKeysScalarUnicode doc`)**: no unpaired UTF-16
     surrogates in object keys.
- `jq_of_rfcTextGraph_found` and `jq_of_strictJsonbGraph_found` connect singular `.found`
  observations directly to `Jq.eval` and `Jq.getPath` on scalar-Unicode documents.

### Important semantic limits for `jq` path-support diagrams

1. **Support is a set; output order and repeats belong to the `jq` program.**
   `Prog.support : Finset ReadPath` is the finite set of paths read by `P`, while
   `Prog.schedule : List ReadPath` records every read in output order with repetitions
   (`JqPathSupport.outputs_eq_readAll`). Two programs with the exact same support set
   (for example `.a, .b` vs `.b, .a` vs `.a, .a, .b`) produce different output orders or
   multiplicities (`Jq.Outcome`).
2. **Outside `AllReach`, strict path observations and `jq` intentionally diverge.**
   No `jq` agreement is claimed when a scheduled read fails: `JqPathSupport` and
   `Adapters` report `.error (.miss p)` on absent paths and `.error (.invalid p e)` on
   duplicate keys (`JqPathSupport.outputs_error_miss`, `outputs_error_invalid`), whereas
   `jq` returns `null` on missing keys and is last-wins on duplicate keys.
3. **No full `jq` factorization claim.**
   `JqPathSupport.Prog` is an explicit static fragment. Arbitrary `jq` filters
   (recursion, dynamic computed keys, stream-dependent indexing, variable bindings,
   arbitrary object/array construction) do not factor through a static finite set of
   singular paths.
4. **No independent-correlations claim.**
   `Prog.outputs ω` evaluates a program on **one joint observation** `ω` of a single
   document: path observations on one document are correlated (observing a value at path
   `p` constrains prefixes of `p` and array lengths for end-relative `$[#-d]` steps).

## 5. Checked examples

```lean
import Silmaril.Formats.JsonQuery.Adapters.Thms

open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.Adapters

-- Four-way observation separation on RFC 8259 JSON text:
--   observeRfcText invalidJsonBytes [.absolute (.key "empty")] = .decodeFailed
--   observeRfcText sampleJsonBytes  [.absolute (.key "absent")] = .ok .missing
--   observeRfcText sampleJsonBytes  [.absolute (.key "empty")]  = .ok (.found (.scalar none))
--   observeRfcText dupJsonBytes     [.absolute (.key "b")]      = .ok (.lookupError (.duplicateKey "b"))

-- Unconditional JSONB → RFC text commutation for every ReadPath q:
#check JsonFormat.Hom.query_onBytes jsonbToRfcTextHom

-- Restricted-carrier RFC text → JSONB commutation for every ReadPath q:
#check JsonFormat.Hom.query_onBytes boundedTextToJsonbHom

-- Relational interpreter graph commutation for any format morphism f : F ⟶ G:
#check formatGraph_onBytes
```

See [`Silmaril.Formats.JsonQuery.Adapters.Examples`](../../../Silmaril/Formats/JsonQuery/Adapters/Examples.lean)
for the complete compiled proofs of these checks.

## 6. Related modules

- [`Silmaril.Formats.JsonQuery.Category.Thms`](../../../Silmaril/Formats/JsonQuery/Category/Thms.lean) — `JsonVariant`, `JsonFormat`, `Over (Q → O)` equivalence.
- [`Silmaril.Formats.JsonQuery.Interpreter.Thms`](../../../Silmaril/Formats/JsonQuery/Interpreter/Thms.lean) — complete lattice `RelInterp B Q O`, `PartialInterp.graphEmb`, meets, compatible joins, and conflicts.
- [`Silmaril.Formats.JsonQuery.JqPathSupport.Thms`](../../../Silmaril/Formats/JsonQuery/JqPathSupport/Thms.lean) — finite path-support `Prog`, support factorization, `Jq.eval` agreement, and `liftFormatFunctor`.
- [`Silmaril.Formats.JsonQuery.Adapters.Thms`](../../../Silmaril/Formats/JsonQuery/Adapters/Thms.lean) — concrete RFC 8259 JSON text and strict SQLite JSONB adapters, `formatToRel`, `JsonFormat.Hom` bridges, and lifted `jq` commutation.
- [`Silmaril.Formats.JsonQuery.Thms`](../../../Silmaril/Formats/JsonQuery/Thms.lean) & [`Jsonb.Thms`](../../../Silmaril/Formats/JsonQuery/Jsonb/Thms.lean) — RFC 6901, SQLite JSON path, `JsonPathProfile`, and `jq` cross-query correspondence.

# Categories of JSON Variants, Formats, and Relational Interpreters

This guide explains how Silmaril organizes JSON AST variants, wire formats, and
byte-level path-query interpreters using:

- [`Silmaril.Formats.JsonQuery.Category.Thms`](../../../Silmaril/Formats/JsonQuery/Category/Thms.lean) —
  categories `JsonVariant Q O` and `JsonFormat Q O`, forgetful functors, and induced
  byte-level query commutation (`JsonFormat.Hom.interpret_onBytes`, `query_onBytes`).
- [`Silmaril.Formats.JsonQuery.Adapters.Thms`](../../../Silmaril/Formats/JsonQuery/Adapters/Thms.lean) —
  concrete checked adapters for **RFC 8259 JSON text** (`JsonWire.parse?`) and **strict
  SQLite 3.54.1 JSONB** (`Jsonb.decodeJsonbToRfcTree?`), a joint observation model
  (`PathObs` / `ByteObs`), restricted-carrier and unconditional format morphisms,
  relational interpreter graphs (`formatGraph`), and singular-path `jq` agreement.
- [`Silmaril.Formats.JsonQuery.Adapters.Examples`](../../../Silmaril/Formats/JsonQuery/Adapters/Examples.lean) —
  compiled, kernel-checked examples for every diagram and separation law below.

```sh
lake build --wfail \
  +Silmaril.Formats.JsonQuery.Category.Examples \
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
1. A partial deterministic byte-level evaluator `F.query : F.Bytes → Q → Option O`
   (`none` = decode failure; `some o` = decoded document with query observation `o`).
2. A functional relational interpreter graph `formatGraph F : F.Bytes → Q → O → Prop`
   defined by `formatGraph F b q o ↔ F.query b q = some o`, equivalently
   `∃ a, F.decode b = some a ∧ F.variant.denote a q = o` (`formatGraph_iff`).
   By `formatGraph_onBytes`, every format morphism `f : F ⟶ G` commutes with `formatGraph`.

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

## 4. Connecting singular path queries and `jq` (scope and limits)

For any singular `JsonPathProfile.ReadPath` that resolves to `.found target` on a
scalar-Unicode document (`AllKeysScalarUnicode`), the byte-level relational graphs
agree directly with `jq` 1.8.1 evaluation (`jq_of_rfcTextGraph_found`,
`jq_of_strictJsonbGraph_found`):

```text
  Bytes (RFC text or strict JSONB)
        │
        │  decodeRfcText / decodeStrictJsonb  (commutes via boundedTextToJsonbHom / jsonbToRfcTextHom)
        ▼
    WireAst  (AllKeysScalarUnicode)
       ╱ ╲
      ╱   ╲  denoteReadPathWire · q = .found target
     ▼     ▼
  PathObs   Jq.eval env (readPathToJqExpr q) a = Jq.Outcome.pure target
            Jq.getPath a (readPathToJqPath q) = Jq.Outcome.pure target
```

### Important semantic limits for `jq` path-support diagrams

When lifting `jq` programs to sets of path queries (finite path support):

1. **Support is a set; output order and repeats belong to the `jq` program.**
   Knowing the finite set of paths `S` a `jq` filter reads determines which path
   observations can affect the result, but a `jq` evaluation produces an **ordered
   multi-value stream** (`Jq.Outcome`, with `outputs : List V` and `error? : Option EvalError`).
   Two programs with the exact same path support (for example `.a, .b` vs `.b, .a` vs
   `.a, .a, .b`) produce different output orders or multiplicities.
2. **No full `jq` factorization claim.**
   Arbitrary `jq` filters (recursion, dynamic computed keys, stream-dependent indexing,
   variable bindings, object/array construction) do not factor through a static finite
   set of singular paths without explicit syntactic/semantic side conditions.
3. **No independent-correlations claim.**
   Path observations on a single JSON document are not independent: observing a value
   at path `p` constrains prefixes of `p` and sibling structure (e.g. array lengths
   for end-relative `$[#-d]` steps).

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

## 6. Related modules and companion work

- **Merged on `main`**:
  - [`Silmaril.Formats.JsonQuery.Category.Thms`](../../../Silmaril/Formats/JsonQuery/Category/Thms.lean) — `JsonVariant`, `JsonFormat`, `Over (Q → O)` equivalence.
  - [`Silmaril.Formats.JsonQuery.Adapters.Thms`](../../../Silmaril/Formats/JsonQuery/Adapters/Thms.lean) — concrete RFC 8259 JSON text and strict SQLite JSONB adapters, `formatGraph`, and `JsonFormat.Hom` bridges.
  - [`Silmaril.Formats.JsonQuery.Thms`](../../../Silmaril/Formats/JsonQuery/Thms.lean) & [`Jsonb.Thms`](../../../Silmaril/Formats/JsonQuery/Jsonb/Thms.lean) — RFC 6901, SQLite JSON path, `JsonPathProfile`, and `jq` cross-query correspondence.
- **Companion work (integrated once merged on `main`)**:
  - Complete lattice of relational interpreters `RelInterp B Q O := B → Q → O → Prop` with `PartialInterp.graph` embedding (`Silmaril.Formats.JsonQuery.Interpreter`, PR #10014): `formatGraph F` already has the exact type `F.Bytes → Q → O → Prop` and functional graph shape (`formatGraph_functional`) to embed directly into `RelInterp`.
  - Finite path-support `jq` factorization (`Silmaril.Formats.JsonQuery.JqPathSupport`): composes with `JsonFormat.Hom.query_onBytes` and `formatGraph_onBytes` once its public theorem signatures land on `main`.

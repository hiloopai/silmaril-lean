module

public import Silmaril.Formats.JsonQuery.Category.Defs
public import Silmaril.Formats.JsonQuery.Interpreter.Defs
public import Silmaril.Formats.JsonQuery.JqPathSupport.Defs
public import Silmaril.Formats.JsonQuery.Jsonb.Defs
public import Silmaril.Formats.JsonPathProfile.Defs

/-!
# Format Adapters & Joint Observation Model (`Silmaril.Formats.JsonQuery.Adapters`)

Concrete checked adapters connecting RFC 8259 JSON text (`JsonWire.parse?`) and
strict SQLite 3.54.1 JSONB (`Jsonb.decodeJsonbToRfcTree?`) over a shared AST
(`JsonWire.Ast JsonWire.Decimal`, isomorphic to `Json.Tree.Rfc`) and a shared
joint observation model (`PathObs` / `ByteObs`).

## Design invariants

1. **Joint observation separation**:
   * `ByteObs.decodeFailed` (or `none` at the `Option (PathObs V)` / partial-interpreter
     level): malformed input bytes or out-of-domain JSONB (e.g. JSON5 tags).
   * `ByteObs.ok .missing` (`some .missing`): document decoded, path absent.
   * `ByteObs.ok (.found (.scalar none))` (`some (.found (.scalar none))`): document
     decoded, path present with JSON `null`.
   * `ByteObs.ok (.lookupError err)` (`some (.lookupError err)`): document decoded,
     path lookup rejected (e.g. duplicate object key under strict singular lookup).
2. **Honest domain bounds (no false global morphism)**:
   * Strict SQLite 3.54.1 JSONB → RFC 8259 JSON text (`jsonbToRfcText`) commutes
     unconditionally on all `Bytes` (via `JsonWire.parse_encode`).
   * RFC 8259 JSON text → strict SQLite 3.54.1 JSONB (`boundedTextToJsonb`) requires
     SQLite 3.54.1's nesting depth (`≤ Sqlite.Jsonb.maxDepth`) and encoded size
     (`< 2 ^ 32`) limits, captured explicitly by `JsonbFits` and the restricted
     carrier `BoundedRfcTextBytes`.
   * Canonical JSONB header normalization (`reencodeStrictJsonb`) is an unconditional
     observation-preserving endomorphism on all `Bytes` (via `Sqlite.Jsonb.decode_encode_idempotent`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Adapters

open Silmaril.Formats
open Silmaril.Formats.JsonQuery

/-! ## Joint observation model -/

/-- AST-level observation of a path query on a decoded JSON value `V`.
Keeps a present value (including JSON `null`) strictly distinct from an absent
path (`missing`) and from a lookup error (`lookupError`, e.g. duplicate key). -/
inductive PathObs (V : Type) where
  | found (value : V)
  | missing
  | lookupError (error : JsonWire.Path.LookupError)
  deriving DecidableEq

namespace PathObs

/-- Lift a `JsonPathProfile.resolve` (`Except LookupError (Option V)`) outcome into `PathObs V`. -/
def ofLookup {V : Type} : Except JsonWire.Path.LookupError (Option V) → PathObs V
  | .ok (some v) => .found v
  | .ok none => .missing
  | .error e => .lookupError e

/-- Lift an `Option V` (such as `SqlitePath.queryOnWireAst`, which never fails lookup)
into `PathObs V`. -/
def ofOption {V : Type} : Option V → PathObs V
  | some v => .found v
  | none => .missing

/-- Functorial map over the observed value carrier. -/
def map {V W : Type} (f : V → W) : PathObs V → PathObs W
  | .found v => .found (f v)
  | .missing => .missing
  | .lookupError e => .lookupError e

end PathObs

/-- Byte-level observation of a path query on raw bytes, explicitly separating
decoder failure (`decodeFailed`) from AST-level path outcomes (`ok obs`). -/
inductive ByteObs (V : Type) where
  | decodeFailed
  | ok (obs : PathObs V)
  deriving DecidableEq

namespace ByteObs

/-- Convert a partial-interpreter result `Option (PathObs V)` to `ByteObs V`. -/
def ofOption {V : Type} : Option (PathObs V) → ByteObs V
  | none => .decodeFailed
  | some obs => .ok obs

/-- Convert `ByteObs V` back to a partial-interpreter result `Option (PathObs V)`. -/
def toOption {V : Type} : ByteObs V → Option (PathObs V)
  | .decodeFailed => none
  | .ok obs => some obs

end ByteObs

/-- Canonical wire AST carrier shared by the checked JSON text and strict SQLite JSONB adapters. -/
abbrev WireAst := JsonWire.Ast JsonWire.Decimal

/-- Canonical observation type for `WireAst` path queries. -/
abbrev WirePathObs := PathObs WireAst

/-! ## Shared AST denotation maps (`Ast → Q → O`) -/

/-- Singular path denotation on `WireAst` via `JsonPathProfile.resolve`
(covers RFC 9535 singular queries and SQLite read-admissible paths, including
end-relative `$[#-d]` / `$[-d]`). -/
def denoteReadPathWire (a : WireAst) (q : JsonPathProfile.ReadPath) : WirePathObs :=
  PathObs.ofLookup (JsonPathProfile.resolve a q)

/-- Singular path denotation on `Json.Tree.Rfc`, valued in the same `WirePathObs`
observation space via the lossless `treeToWireAst` isomorphism. -/
def denoteReadPathRfc (t : Json.Tree.Rfc) (q : JsonPathProfile.ReadPath) : WirePathObs :=
  denoteReadPathWire (treeToWireAst t) q

/-- SQLite 3.54.1 first-match path denotation on `WireAst`. -/
def denoteSqlitePathWire (a : WireAst) (q : Sqlite.JsonPath.Path) : WirePathObs :=
  PathObs.ofOption (SqlitePath.queryOnWireAst a q)

/-- SQLite 3.54.1 first-match path denotation on `Json.Tree.Rfc`. -/
def denoteSqlitePathRfc (t : Json.Tree.Rfc) (q : Sqlite.JsonPath.Path) : WirePathObs :=
  denoteSqlitePathWire (treeToWireAst t) q

/-! ## Concrete format decoders (`Bytes → Option WireAst`) -/

/-- Checked RFC 8259 JSON text byte decoder (`JsonWire.parse?`). -/
def decodeRfcText (b : Bytes) : Option WireAst :=
  JsonWire.parse? b

/-- Strict SQLite 3.54.1 JSONB byte decoder projected into the RFC 8259 `WireAst` domain
(`Sqlite.Jsonb.decode?` followed by `Sqlite.Jsonb.Json.toJsonTree?` and `treeToWireAst`).
Rejects malformed JSONB wire bytes and JSON5 tags (`int5`, `float5`, `text5`). -/
def decodeStrictJsonb (b : Bytes) : Option WireAst :=
  (Jsonb.decodeJsonbToRfcTree? b).map treeToWireAst

/-! ## Byte-level query evaluators and relational interpreter graphs -/

/-- Evaluate a `JsonPathProfile.ReadPath` on RFC 8259 JSON text bytes (`none` = decode failure). -/
def queryRfcText (b : Bytes) (q : JsonPathProfile.ReadPath) : Option WirePathObs :=
  (decodeRfcText b).map (fun a => denoteReadPathWire a q)

/-- Observe a `JsonPathProfile.ReadPath` on RFC 8259 JSON text bytes as `ByteObs WireAst`. -/
def observeRfcText (b : Bytes) (q : JsonPathProfile.ReadPath) : ByteObs WireAst :=
  ByteObs.ofOption (queryRfcText b q)

/-- Evaluate a `JsonPathProfile.ReadPath` on strict SQLite JSONB bytes (`none` = decode failure). -/
def queryStrictJsonb (b : Bytes) (q : JsonPathProfile.ReadPath) : Option WirePathObs :=
  (decodeStrictJsonb b).map (fun a => denoteReadPathWire a q)

/-- Observe a `JsonPathProfile.ReadPath` on strict SQLite JSONB bytes as `ByteObs WireAst`. -/
def observeStrictJsonb (b : Bytes) (q : JsonPathProfile.ReadPath) : ByteObs WireAst :=
  ByteObs.ofOption (queryStrictJsonb b q)

/-- Evaluate a `Sqlite.JsonPath.Path` on RFC 8259 JSON text bytes (`none` = decode failure). -/
def querySqliteRfcText (b : Bytes) (q : Sqlite.JsonPath.Path) : Option WirePathObs :=
  (decodeRfcText b).map (fun a => denoteSqlitePathWire a q)

/-- Evaluate a `Sqlite.JsonPath.Path` on strict SQLite JSONB bytes (`none` = decode failure). -/
def querySqliteStrictJsonb (b : Bytes) (q : Sqlite.JsonPath.Path) : Option WirePathObs :=
  (decodeStrictJsonb b).map (fun a => denoteSqlitePathWire a q)

/-- Relational graph of a deterministic partial byte-level interpreter (`B → Q → O → Prop`). -/
def relOfPartial {B Q O : Type} (f : B → Q → Option O) : B → Q → O → Prop :=
  fun b q o => f b q = some o

/-- Relational interpreter graph for RFC 8259 JSON text bytes on `JsonPathProfile.ReadPath`. -/
def rfcTextGraph : Bytes → JsonPathProfile.ReadPath → WirePathObs → Prop :=
  relOfPartial queryRfcText

/-- Relational interpreter graph for strict SQLite 3.54.1 JSONB bytes on `JsonPathProfile.ReadPath`. -/
def strictJsonbGraph : Bytes → JsonPathProfile.ReadPath → WirePathObs → Prop :=
  relOfPartial queryStrictJsonb

/-! ## Codec bounds, restricted carrier, and cross-format byte translations -/

/-- SQLite 3.54.1 JSONB representability bounds for a `WireAst`: nesting depth at most
`Sqlite.Jsonb.maxDepth` (1000) and encoded payload size strictly below `2 ^ 32` bytes. -/
def JsonbFits (a : WireAst) : Prop :=
  (Sqlite.Jsonb.Json.ofJsonTree (wireAstToTree a)).depth ≤ Sqlite.Jsonb.maxDepth ∧
  (Sqlite.Jsonb.Json.ofJsonTree (wireAstToTree a)).encodeList.length < 2 ^ 32

/-- Encode a `WireAst` into canonical strict SQLite 3.54.1 JSONB bytes via `Json.Tree.Rfc`. -/
def encodeWireAstToStrictJsonb (a : WireAst) : Bytes :=
  Jsonb.encodeRfcTreeToJsonb (wireAstToTree a)

/-- Restricted RFC 8259 JSON text byte carrier whose valid parses satisfy SQLite 3.54.1's
depth and `2 ^ 32`-byte JSONB encoding bounds. Invalid JSON bytes are still permitted
(vacuously satisfying `fits`) so decode failure is preserved across translation. -/
structure BoundedRfcTextBytes where
  bytes : Bytes
  fits : ∀ a, JsonWire.parse? bytes = some a → JsonbFits a

/-- Translate bounded RFC 8259 JSON text bytes into strict SQLite 3.54.1 JSONB bytes.
Invalid JSON text maps to `Bytes.empty`, which fails `decodeStrictJsonb`. -/
def boundedTextToJsonb (b : BoundedRfcTextBytes) : Bytes :=
  match JsonWire.parse? b.bytes with
  | some a => encodeWireAstToStrictJsonb a
  | none => Bytes.empty

/-- Translate strict SQLite 3.54.1 JSONB bytes into RFC 8259 JSON text bytes.
Invalid or non-RFC (e.g. JSON5) JSONB bytes map to `Bytes.empty`, which fails `decodeRfcText`. -/
def jsonbToRfcText (b : Bytes) : Bytes :=
  match decodeStrictJsonb b with
  | some a => JsonWire.encode a
  | none => Bytes.empty

/-- Normalize any decodable SQLite 3.54.1 JSONB blob to canonical minimal headers
(leaving undecodable bytes unchanged). -/
def reencodeStrictJsonb (b : Bytes) : Bytes :=
  match Sqlite.Jsonb.decode b with
  | .ok n => Sqlite.Jsonb.encode n
  | .error _ => b

/-! ## `JsonVariant` and `JsonFormat` instances (`Silmaril.Formats.JsonQuery.Category`) -/

/-- `WireAst` as a `JsonVariant` over `JsonPathProfile.ReadPath` and `WirePathObs`. -/
def wireReadPathVariant : JsonVariant JsonPathProfile.ReadPath WirePathObs :=
  ⟨WireAst, denoteReadPathWire⟩

/-- `Json.Tree.Rfc` as a `JsonVariant` over `JsonPathProfile.ReadPath` and `WirePathObs`. -/
def rfcTreeReadPathVariant : JsonVariant JsonPathProfile.ReadPath WirePathObs :=
  ⟨Json.Tree.Rfc, denoteReadPathRfc⟩

/-- `WireAst` as a `JsonVariant` over `Sqlite.JsonPath.Path` and `WirePathObs`. -/
def wireSqlitePathVariant : JsonVariant Sqlite.JsonPath.Path WirePathObs :=
  ⟨WireAst, denoteSqlitePathWire⟩

/-- Checked RFC 8259 JSON text format over `JsonPathProfile.ReadPath` and `WirePathObs`. -/
def rfcTextFormat : JsonFormat JsonPathProfile.ReadPath WirePathObs :=
  ⟨Bytes, wireReadPathVariant, decodeRfcText⟩

/-- Restricted RFC 8259 JSON text format whose valid inputs satisfy SQLite 3.54.1's
depth (`≤ 1000`) and size (`< 2 ^ 32`) JSONB encoding bounds. -/
def boundedRfcTextFormat : JsonFormat JsonPathProfile.ReadPath WirePathObs :=
  rfcTextFormat.comap BoundedRfcTextBytes.bytes

/-- Strict SQLite 3.54.1 JSONB format (RFC 8259 projection) over `JsonPathProfile.ReadPath`
and `WirePathObs`. -/
def strictJsonbFormat : JsonFormat JsonPathProfile.ReadPath WirePathObs :=
  ⟨Bytes, wireReadPathVariant, decodeStrictJsonb⟩

/-- Checked RFC 8259 JSON text format over `Sqlite.JsonPath.Path` and `WirePathObs`. -/
def rfcTextSqliteFormat : JsonFormat Sqlite.JsonPath.Path WirePathObs :=
  ⟨Bytes, wireSqlitePathVariant, decodeRfcText⟩

/-- Strict SQLite 3.54.1 JSONB format over `Sqlite.JsonPath.Path` and `WirePathObs`. -/
def strictJsonbSqliteFormat : JsonFormat Sqlite.JsonPath.Path WirePathObs :=
  ⟨Bytes, wireSqlitePathVariant, decodeStrictJsonb⟩

/-- Relational interpreter graph `F.Bytes → Q → O → Prop` induced by any `JsonFormat Q O`. -/
def formatGraph {Q O : Type} (F : JsonFormat Q O) : F.Bytes → Q → O → Prop :=
  relOfPartial F.query

/-! ## Connection to `Interpreter` (`PartialInterp` / `RelInterp` complete lattice) -/

/-- Lift any `JsonFormat Q O` into a deterministic `Interpreter.PartialInterp F.Bytes Q O`. -/
def formatToPartial {Q O : Type} (F : JsonFormat Q O) :
    Interpreter.PartialInterp F.Bytes Q O :=
  Interpreter.PartialInterp.of F.query

/-- Embed any `JsonFormat Q O` into the complete lattice `Interpreter.RelInterp F.Bytes Q O`
via `PartialInterp.graph`. -/
def formatToRel {Q O : Type} (F : JsonFormat Q O) :
    Interpreter.RelInterp F.Bytes Q O :=
  (formatToPartial F).graph

/-- Partial deterministic interpreter for RFC 8259 JSON text bytes on `ReadPath`. -/
def rfcTextPartial :
    Interpreter.PartialInterp Bytes JsonPathProfile.ReadPath WirePathObs :=
  formatToPartial rfcTextFormat

/-- Partial deterministic interpreter for strict SQLite 3.54.1 JSONB bytes on `ReadPath`. -/
def strictJsonbPartial :
    Interpreter.PartialInterp Bytes JsonPathProfile.ReadPath WirePathObs :=
  formatToPartial strictJsonbFormat

/-- Relational interpreter for RFC 8259 JSON text bytes in `RelInterp Bytes ReadPath WirePathObs`. -/
def rfcTextRel :
    Interpreter.RelInterp Bytes JsonPathProfile.ReadPath WirePathObs :=
  formatToRel rfcTextFormat

/-- Relational interpreter for strict SQLite 3.54.1 JSONB bytes in `RelInterp Bytes ReadPath WirePathObs`. -/
def strictJsonbRel :
    Interpreter.RelInterp Bytes JsonPathProfile.ReadPath WirePathObs :=
  formatToRel strictJsonbFormat

/-! ## Connection to `JqPathSupport` (`JsonFormat ReadPath JqPathSupport.Obs`) -/

/-- Checked RFC 8259 JSON text format valued in `JqPathSupport.Obs`. -/
def rfcTextObsFormat : JsonFormat JsonPathProfile.ReadPath JqPathSupport.Obs :=
  ⟨Bytes, JqPathSupport.pathVariant, decodeRfcText⟩

/-- Restricted RFC 8259 JSON text format valued in `JqPathSupport.Obs` (under `JsonbFits`). -/
def boundedRfcTextObsFormat : JsonFormat JsonPathProfile.ReadPath JqPathSupport.Obs :=
  rfcTextObsFormat.comap BoundedRfcTextBytes.bytes

/-- Strict SQLite 3.54.1 JSONB format valued in `JqPathSupport.Obs`. -/
def strictJsonbObsFormat : JsonFormat JsonPathProfile.ReadPath JqPathSupport.Obs :=
  ⟨Bytes, JqPathSupport.pathVariant, decodeStrictJsonb⟩

end Silmaril.Formats.JsonQuery.Adapters

module

public import Lean.Data.Json
public import Silmaril.Formats.Json.Tree.Defs
public import Silmaril.Formats.JsonWire.Defs
public import Silmaril.Formats.JsonWire.Path.Defs
public import Silmaril.Formats.JsonPathProfile.Defs
public import Silmaril.Formats.JsonPointer.Defs
public import Silmaril.Formats.Jq.Defs

/-!
# Neutral JSON Query Integration (`Silmaril.Formats.JsonQuery`)

Reusable, carrier-generic query APIs unifying Silmaril's existing JSON query languages:
* **RFC 6901 JSON Pointer** (`Silmaril.Formats.JsonPointer`): plain (§3), JSON-string (§5),
  and URI-fragment (§6) syntax over typed values and raw UTF-8 bytes.
* **`jq` 1.8.1 core subset** (`Silmaril.Formats.Jq`): compiled and source-string filters
  returning ordered multi-value `Jq.Outcome` streams with pre-error outputs preserved.
* **Absolute singular JSON paths** (`Silmaril.Formats.JsonPathProfile`): RFC 9535 singular
  and SQLite single-path read profiles over `JsonWire.Ast`.

## Design invariants

1. **Stage separation**: malformed document bytes (`JsonDocError`), malformed query syntax
   (`PointerQueryError` / `Jq.ParseError` / admission errors), and evaluation outcomes
   (`JsonPointer.ResolveError`, `JsonWire.Path.LookupError` + `Option`, `Jq.Outcome` with
   `Option Jq.EvalError`) are never conflated.
2. **Carrier policy preservation**:
   * `Json.Tree.Rfc` and `JsonWire.Ast JsonWire.Decimal` preserve object member order,
     duplicate keys, exact finite decimals, and UTF-16 code units.
   * `JsonPointer.OrderedJson` preserves object member order and duplicate keys over scalar
     Unicode strings and raw number lexemes.
   * `Lean.Json` stores object keys in sorted `Std.TreeMap.Raw` order (`Json.parse` rejects
     duplicates; `Json.mkObj` overwrites duplicates).
3. **Aligned carrier views**: `JsonPointerView` instances for `Json.Tree` and `JsonWire.Ast`
   and `Jq.JsonCarrier` for `JsonWire.Ast JsonWire.Decimal` align container views across
   RFC 6901 and `jq`, enabling exact cross-query commutation theorems in
   `Silmaril.Formats.JsonQuery.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery

universe u

/-! ## Structured error types (stage separation) -/

/-- Errors decoding a JSON document from text or raw bytes. -/
inductive JsonDocError where
  /-- Input bytes are not valid strict RFC 3629 UTF-8. -/
  | invalidUtf8 (error : JsonPointer.Utf8Error)
  /-- Text failed a string-based JSON parser (`Lean.Json.parse` or `OrderedJson.parse`). -/
  | invalidJson (detail : String)
  /-- Bytes failed the exact RFC 8259 byte parser (`Json.Tree.parse?` or `JsonWire.parse?`). -/
  | invalidRfc8259Bytes
  deriving DecidableEq, BEq, Repr

/-- Errors parsing an RFC 6901 JSON Pointer in any of its standard representations. -/
inductive PointerQueryError where
  /-- Plain RFC 6901 §3 syntax error. -/
  | plain (error : JsonPointer.ParseError)
  /-- RFC 6901 §6 URI fragment identifier error. -/
  | uriFragment (error : JsonPointer.UriFragmentError)
  /-- RFC 6901 §5 JSON string representation error. -/
  | jsonString (error : JsonPointer.JsonStringPointerError)
  /-- Plain RFC 6901 §3 UTF-8 byte parsing error. -/
  | plainBytes (error : JsonPointer.BytesParseError)
  deriving DecidableEq, BEq, Repr

/-- Staged errors for RFC 6901 evaluation: document decode, pointer parse, or resolution. -/
inductive PointerEvalError where
  | doc (error : JsonDocError)
  | query (error : PointerQueryError)
  | resolve (error : JsonPointer.ResolveError)
  deriving DecidableEq, BEq, Repr

/-- Pre-evaluation errors for `jq` queries over text or bytes.
Runtime `Jq.EvalError` values remain inside `Jq.Outcome.error?` so that outputs emitted
before a runtime error are never discarded. -/
inductive JqStageError where
  | doc (error : JsonDocError)
  | query (error : Jq.ParseError)
  deriving DecidableEq, Repr

/-- Staged errors for singular `JsonPathProfile` reads over RFC 8259 wire JSON bytes.
Absence is represented as `.ok none`, distinct from present JSON `null`
(`.ok (some (.scalar none))`) and from duplicate-key errors (`.error (.lookup ...)`). -/
inductive SingularPathError where
  | doc (error : JsonDocError)
  | rfc9535Admission (error : JsonPathProfile.Rfc9535.AdmissionError)
  | sqliteAdmission (error : JsonPathProfile.SQLite.AdmissionError)
  | lookup (error : JsonWire.Path.LookupError)
  deriving DecidableEq, Repr

/-! ## Lossless carrier conversions between `JsonWire.Ast` and `Json.Tree.Rfc` -/

/-- Convert a `JsonWire.Decimal` to a `Json.Decimal` without changing any field. -/
def wireDecimalToJson (d : JsonWire.Decimal) : Json.Decimal :=
  ⟨d.negative, d.coefficient, d.exponent⟩

/-- Convert a `Json.Decimal` to a `JsonWire.Decimal` without changing any field. -/
def jsonDecimalToWire (d : Json.Decimal) : JsonWire.Decimal :=
  ⟨d.negative, d.coefficient, d.exponent⟩

/-- Convert a `JsonWire.Atom JsonWire.Decimal` to `Json.Atom Json.Decimal`. -/
def wireAtomToJson : JsonWire.Atom JsonWire.Decimal → Json.Atom Json.Decimal
  | .bool b => .bool b
  | .string us => .string us
  | .number d => .number (wireDecimalToJson d)

/-- Convert a `Json.Atom Json.Decimal` to `JsonWire.Atom JsonWire.Decimal`. -/
def jsonAtomToWire : Json.Atom Json.Decimal → JsonWire.Atom JsonWire.Decimal
  | .bool b => .bool b
  | .string us => .string us
  | .number d => .number (jsonDecimalToWire d)

/-- Convert a `JsonWire.Scalar JsonWire.Decimal` to `Json.Scalar Json.Decimal`. -/
def wireScalarToJson : JsonWire.Scalar JsonWire.Decimal → Json.Scalar Json.Decimal :=
  Option.map wireAtomToJson

/-- Convert a `Json.Scalar Json.Decimal` to `JsonWire.Scalar JsonWire.Decimal`. -/
def jsonScalarToWire : Json.Scalar Json.Decimal → JsonWire.Scalar JsonWire.Decimal :=
  Option.map jsonAtomToWire

mutual
  /-- Lossless conversion from `JsonWire.Ast JsonWire.Decimal` to `Json.Tree.Rfc`,
  preserving member order, duplicate keys, UTF-16 code units, and exact decimals. -/
  def wireAstToTree : JsonWire.Ast JsonWire.Decimal → Json.Tree.Rfc
    | .scalar s => .scalar (wireScalarToJson s)
    | .list xs => .array (wireArrayToTree xs)
    | .map xs => .object (wireObjectToTree xs)

  def wireArrayToTree : JsonWire.Syn JsonWire.Decimal .arr → List Json.Tree.Rfc
    | .nil => []
    | .cons x xs => wireAstToTree x :: wireArrayToTree xs

  def wireObjectToTree : JsonWire.Syn JsonWire.Decimal .obj → List (Json.Units × Json.Tree.Rfc)
    | .objNil => []
    | .objCons k v xs => (k, wireAstToTree v) :: wireObjectToTree xs
end

mutual
  /-- Lossless conversion from `Json.Tree.Rfc` to `JsonWire.Ast JsonWire.Decimal`,
  inverse to `wireAstToTree`. -/
  def treeToWireAst : Json.Tree.Rfc → JsonWire.Ast JsonWire.Decimal
    | .scalar s => .scalar (jsonScalarToWire s)
    | .array xs => .list (treeArrayToWire xs)
    | .object xs => .map (treeObjectToWire xs)

  def treeArrayToWire : List Json.Tree.Rfc → JsonWire.Syn JsonWire.Decimal .arr
    | [] => .nil
    | x :: xs => .cons (treeToWireAst x) (treeArrayToWire xs)

  def treeObjectToWire : List (Json.Units × Json.Tree.Rfc) → JsonWire.Syn JsonWire.Decimal .obj
    | [] => .objNil
    | (k, v) :: xs => .objCons k (treeToWireAst v) (treeObjectToWire xs)
end

/-- Convert a `JsonWire.Decimal` to `Jq.Num` without rounding. -/
def wireDecimalToJqNum (d : JsonWire.Decimal) : Jq.Num :=
  Jq.Num.ofDecimal (wireDecimalToJson d)

/-- Convert a `Jq.Num` to `JsonWire.Decimal` without rounding. -/
def jqNumToWireDecimal (n : Jq.Num) : JsonWire.Decimal :=
  jsonDecimalToWire (Jq.Num.toDecimal n)

/-! ## Carrier instances for `Json.Tree` and `JsonWire.Ast` -/

/-- `JsonPointerView` for `Json.Tree N`.
Object keys are decoded via `Jq.unitsToStringLossy` so that this view agrees with
`Jq.instJsonCarrierJsonTreeRfc` on every tree, and agrees with exact `Json.unitsString?`
on all scalar-Unicode trees (`AllKeysScalarUnicode`). Preserves member order and
duplicate keys. -/
instance instJsonPointerViewJsonTree {N : Type} : JsonPointer.JsonPointerView (Json.Tree N) where
  view
    | .object members => .object (members.map fun (k, v) => (Jq.unitsToStringLossy k, v))
    | .array elems => .array elems.toArray
    | .scalar _ => .scalar

/-- `JsonPointerView` for `JsonWire.Ast N`, preserving member order and duplicate keys. -/
instance instJsonPointerViewJsonWireAst {N : Type} :
    JsonPointer.JsonPointerView (JsonWire.Ast N) where
  view
    | .map entries =>
      .object (entries.toEntries.map fun (k, v) => (Jq.unitsToStringLossy k, v))
    | .list elems => .array elems.toList.toArray
    | .scalar _ => .scalar

/-- Helper: build a `JsonWire.Syn N .arr` from a list of elements. -/
def wireListOfList {N : Type} : List (JsonWire.Ast N) → JsonWire.Syn N .arr
  | [] => .nil
  | x :: xs => .cons x (wireListOfList xs)

/-- Helper: build a `JsonWire.Syn N .obj` from an association list of UTF-16 keys. -/
def wireMapOfEntries {N : Type} : List (JsonWire.Units × JsonWire.Ast N) → JsonWire.Syn N .obj
  | [] => .objNil
  | (k, v) :: xs => .objCons k v (wireMapOfEntries xs)

/-- `Jq.JsonCarrier` instance for `JsonWire.Ast JsonWire.Decimal`.
Preserves object key insertion order with last-wins deduplication on `mkObject`,
matching `Jq.instJsonCarrierJsonTreeRfc`. -/
instance instJsonCarrierJsonWireAst : Jq.JsonCarrier (JsonWire.Ast JsonWire.Decimal) where
  view
    | .scalar none => .null
    | .scalar (some (.bool b)) => .bool b
    | .scalar (some (.number d)) => .number (wireDecimalToJqNum d)
    | .scalar (some (.string us)) => .string (Jq.unitsToStringLossy us)
    | .list elems => .array elems.toList
    | .map entries =>
      .object (entries.toEntries.map fun (k, v) => (Jq.unitsToStringLossy k, v))
  mkNull := .scalar none
  mkBool b := .scalar (some (.bool b))
  mkNumber n := .scalar (some (.number (jqNumToWireDecimal n)))
  mkString s := .scalar (some (.string (JsonWire.stringUnits s)))
  mkArray xs := .list (wireListOfList xs)
  mkObject kvs :=
    .map (wireMapOfEntries ((Jq.normalizeEntries kvs).map fun (k, v) =>
      (JsonWire.stringUnits k, v)))

/-! ## Carrier alignment & scalar-Unicode key predicates -/

/-- A JSON carrier whose `JsonPointerView` and `Jq.JsonCarrier` container views agree.
This is the exact carrier-level hypothesis needed for RFC 6901 ↔ `jq` correspondence. -/
class AlignedCarrier (V : Type) [JsonPointer.JsonPointerView V] [Jq.JsonCarrier V] : Prop where
  view_object_iff : ∀ (v : V) (ms : List (String × V)),
    JsonPointer.JsonPointerView.view v = .object ms ↔ Jq.JsonCarrier.view v = .object ms
  view_array_iff : ∀ (v : V) (xs : Array V),
    JsonPointer.JsonPointerView.view v = .array xs ↔ Jq.JsonCarrier.view v = .array xs.toList

/-- Every object key anywhere in a `JsonWire.Ast` consists of valid scalar Unicode
(no unpaired UTF-16 surrogates). Under this hypothesis, UTF-16 key lookup in
`JsonWire.Path` / `JsonPathProfile` agrees identically with `String` key lookup in
`JsonPointer` and `Jq`. -/
def AllKeysScalarUnicode {N : Type} : {i : Silmaril.Formats.JsonIx} → JsonWire.Syn N i → Prop
  | _, .scalar _ => True
  | _, .list xs => AllKeysScalarUnicode xs
  | _, .map xs => AllKeysScalarUnicode xs
  | _, .nil => True
  | _, .cons v vs => AllKeysScalarUnicode v ∧ AllKeysScalarUnicode vs
  | _, .objNil => True
  | _, .objCons k v vs =>
    JsonWire.scalarUnicode k = true ∧ AllKeysScalarUnicode v ∧ AllKeysScalarUnicode vs

/-! ## Shared path translations (RFC 6901 ↔ `JsonWire.Path` / `JsonPathProfile` ↔ `jq`) -/

/-- Format a single decimal digit `0..9` as its ASCII character. -/
def decimalDigitChar (d : Nat) : Char :=
  Char.ofNat ('0'.toNat + d)

/-- Format a positive natural number into canonical ASCII decimal digits (no leading zeros). -/
def posDecimalDigitsAux : Nat → List Char → List Char
  | 0, acc => acc
  | n + 1, acc => posDecimalDigitsAux ((n + 1) / 10) (decimalDigitChar ((n + 1) % 10) :: acc)
termination_by n => n

/-- Canonical RFC 6901 §4 decimal array-index token (`"0"` or `[1-9][0-9]*`). -/
def natToDecimalToken : Nat → String
  | 0 => "0"
  | n + 1 => String.ofList (posDecimalDigitsAux (n + 1) [])

/-- Encode one typed `JsonStep` as an RFC 6901 reference token. -/
def jsonStepToPointerToken : JsonStep → String
  | .key name => name
  | .index i => natToDecimalToken i

/-- Translate a typed `JsonPath` into an RFC 6901 `JsonPointer`. -/
def jsonPathToPointer (path : JsonPath) : JsonPointer.JsonPointer :=
  ⟨path.map jsonStepToPointerToken⟩

/-- Extend a `jq` filter expression by one typed `JsonStep` (non-optional). -/
def jsonStepToJqExpr (base : Jq.Expr) : JsonStep → Jq.Expr
  | .key name => .field base name false
  | .index i => .index base (.lit (.number (.ofNat i))) false

/-- Translate a typed `JsonPath` into a chained `jq` filter expression from `.`. -/
def jsonPathToJqExpr (path : JsonPath) : Jq.Expr :=
  path.foldl jsonStepToJqExpr .identity

/-- Extend a `jq` filter expression by one `JsonPathProfile.ReadStep` (including
from-end indexing `.[-d]` for SQLite `$[#-d]` / RFC 9535 `$[-d]`). -/
def readStepToJqExpr (base : Jq.Expr) : JsonPathProfile.ReadStep → Jq.Expr
  | .absolute step => jsonStepToJqExpr base step
  | .fromEnd d => .index base (.lit (.number (.ofInt (-Int.ofNat d.val)))) false

/-- Translate a `JsonPathProfile.ReadPath` into a chained `jq` filter expression from `.`. -/
def readPathToJqExpr (path : JsonPathProfile.ReadPath) : Jq.Expr :=
  path.foldl readStepToJqExpr .identity

/-- Translate one typed `JsonStep` into a typed `Jq.PathSeg`. -/
def jsonStepToJqPathSeg : JsonStep → Jq.PathSeg
  | .key name => .field name
  | .index i => .index (Int.ofNat i)

/-- Translate a typed `JsonPath` into a typed `Jq.JqPath`. -/
def jsonPathToJqPath (path : JsonPath) : Jq.JqPath :=
  path.map jsonStepToJqPathSeg

/-- Translate one `JsonPathProfile.ReadStep` (including end-relative `$[#-d]` / `$[-d]`)
into a typed `Jq.PathSeg`. -/
def readStepToJqPathSeg : JsonPathProfile.ReadStep → Jq.PathSeg
  | .absolute step => jsonStepToJqPathSeg step
  | .fromEnd d => .index (-Int.ofNat d.val)

/-- Translate a `JsonPathProfile.ReadPath` into a typed `Jq.JqPath`. -/
def readPathToJqPath (path : JsonPathProfile.ReadPath) : Jq.JqPath :=
  path.map readStepToJqPathSeg

/-! ## Document decoders (preserving `JsonDocError`) -/

/-- Decode strict UTF-8 bytes and parse as `Lean.Json`. -/
def parseLeanJsonBytes (bytes : ByteArray) : Except JsonDocError Lean.Json := do
  let text ←
    match JsonPointer.Utf8.decode bytes with
    | .ok s => .ok s
    | .error e => .error (.invalidUtf8 e)
  match Lean.Json.parse text with
  | .ok j => .ok j
  | .error msg => .error (.invalidJson msg)

/-- Parse `Lean.Json` from a `String`. -/
def parseLeanJsonStr (text : String) : Except JsonDocError Lean.Json :=
  match Lean.Json.parse text with
  | .ok j => .ok j
  | .error msg => .error (.invalidJson msg)

/-- Decode strict UTF-8 bytes and parse as duplicate-preserving `JsonPointer.OrderedJson`. -/
def parseOrderedJsonBytes (bytes : ByteArray) : Except JsonDocError JsonPointer.OrderedJson := do
  let text ←
    match JsonPointer.Utf8.decode bytes with
    | .ok s => .ok s
    | .error e => .error (.invalidUtf8 e)
  match JsonPointer.OrderedJson.parse text with
  | .ok j => .ok j
  | .error msg => .error (.invalidJson msg)

/-- Parse RFC 8259 bytes into `Json.Tree.Rfc` (preserving order, duplicates, exact decimals). -/
def parseRfcBytes (bytes : Bytes) : Except JsonDocError Json.Tree.Rfc :=
  match Json.Tree.parse? bytes with
  | some t => .ok t
  | none => .error .invalidRfc8259Bytes

/-- Parse RFC 8259 bytes into `JsonWire.Ast JsonWire.Decimal` (exact RFC 8259 language). -/
def parseWireBytes (bytes : Bytes) : Except JsonDocError (JsonWire.Ast JsonWire.Decimal) :=
  match JsonWire.parse? bytes with
  | some a => .ok a
  | none => .error .invalidRfc8259Bytes

/-! ## Unified RFC 6901 JSON Pointer query APIs -/

/-- Evaluate a parsed RFC 6901 `JsonPointer` directly on any `JsonPointerView` carrier. -/
def queryPointer {V : Type u} [JsonPointer.JsonPointerView V]
    (doc : V) (ptr : JsonPointer.JsonPointer) : Except JsonPointer.ResolveError V :=
  JsonPointer.resolve doc ptr

/-- Parse a plain RFC 6901 §3 pointer string and evaluate it on `doc`. -/
def queryPointerStr {V : Type u} [JsonPointer.JsonPointerView V]
    (doc : V) (ptrStr : String) : Except PointerEvalError V :=
  match JsonPointer.parse ptrStr with
  | .error e => .error (.query (.plain e))
  | .ok ptr =>
    match JsonPointer.resolve doc ptr with
    | .ok v => .ok v
    | .error e => .error (.resolve e)

/-- Parse an RFC 6901 §6 URI fragment identifier (`#...`) and evaluate it on `doc`. -/
def queryPointerUriFragment {V : Type u} [JsonPointer.JsonPointerView V]
    (doc : V) (fragment : String) : Except PointerEvalError V :=
  match JsonPointer.parseUriFragment fragment with
  | .error e => .error (.query (.uriFragment e))
  | .ok ptr =>
    match JsonPointer.resolve doc ptr with
    | .ok v => .ok v
    | .error e => .error (.resolve e)

/-- Parse an RFC 6901 §5 JSON string pointer literal (`"..."`) and evaluate it on `doc`. -/
def queryPointerJsonString {V : Type u} [JsonPointer.JsonPointerView V]
    (doc : V) (jsonStr : String) : Except PointerEvalError V :=
  match JsonPointer.parseJsonStringLiteral jsonStr with
  | .error e => .error (.query (.jsonString e))
  | .ok ptr =>
    match JsonPointer.resolve doc ptr with
    | .ok v => .ok v
    | .error e => .error (.resolve e)

/-- Parse a plain RFC 6901 §3 pointer from UTF-8 bytes and evaluate it on `doc`. -/
def queryPointerBytes {V : Type u} [JsonPointer.JsonPointerView V]
    (doc : V) (ptrBytes : ByteArray) : Except PointerEvalError V :=
  match JsonPointer.parseBytes ptrBytes with
  | .error e => .error (.query (.plainBytes e))
  | .ok ptr =>
    match JsonPointer.resolve doc ptr with
    | .ok v => .ok v
    | .error e => .error (.resolve e)

/-- Decode RFC 8259 bytes as `Json.Tree.Rfc`, then evaluate a plain RFC 6901 pointer string. -/
def queryPointerStrOnRfcBytes (docBytes : Bytes) (ptrStr : String) :
    Except PointerEvalError Json.Tree.Rfc := do
  let doc ← (parseRfcBytes docBytes).mapError PointerEvalError.doc
  queryPointerStr doc ptrStr

/-- Decode RFC 8259 bytes as `JsonWire.Ast JsonWire.Decimal`, then evaluate a plain
RFC 6901 pointer string. -/
def queryPointerStrOnWireBytes (docBytes : Bytes) (ptrStr : String) :
    Except PointerEvalError (JsonWire.Ast JsonWire.Decimal) := do
  let doc ← (parseWireBytes docBytes).mapError PointerEvalError.doc
  queryPointerStr doc ptrStr

/-- Decode RFC 8259 bytes as `JsonWire.Ast JsonWire.Decimal`, then evaluate a parsed
RFC 6901 `JsonPointer`. -/
def queryPointerOnWireBytes (docBytes : Bytes) (ptr : JsonPointer.JsonPointer) :
    Except PointerEvalError (JsonWire.Ast JsonWire.Decimal) := do
  let doc ← (parseWireBytes docBytes).mapError PointerEvalError.doc
  (queryPointer doc ptr).mapError PointerEvalError.resolve

/-- Decode UTF-8 bytes as `Lean.Json`, then evaluate a plain RFC 6901 pointer string. -/
def queryPointerStrOnLeanJsonBytes (docBytes : ByteArray) (ptrStr : String) :
    Except PointerEvalError Lean.Json := do
  let doc ← (parseLeanJsonBytes docBytes).mapError PointerEvalError.doc
  queryPointerStr doc ptrStr

/-- Decode UTF-8 bytes as duplicate-preserving `OrderedJson`, then evaluate a plain
RFC 6901 pointer string. -/
def queryPointerStrOnOrderedJsonBytes (docBytes : ByteArray) (ptrStr : String) :
    Except PointerEvalError JsonPointer.OrderedJson := do
  let doc ← (parseOrderedJsonBytes docBytes).mapError PointerEvalError.doc
  queryPointerStr doc ptrStr

/-! ## Unified `jq` 1.8.1 query APIs -/

/-- Run a pre-compiled `jq` filter directly on any `Jq.JsonCarrier` value. -/
def queryJq {V : Type} [Jq.JsonCarrier V]
    (compiled : Jq.Compiled) (doc : V) (env : Jq.Env V := Jq.Env.empty) : Jq.Outcome V :=
  Jq.runCompiled compiled doc env

/-- Parse and run a `jq` filter string on any `Jq.JsonCarrier` value. -/
def queryJqStr {V : Type} [Jq.JsonCarrier V]
    (filterSrc : String) (doc : V) (env : Jq.Env V := Jq.Env.empty) :
    Except Jq.ParseError (Jq.Outcome V) :=
  Jq.run filterSrc doc env

/-- Decode RFC 8259 bytes as `Json.Tree.Rfc`, parse a `jq` filter, and evaluate it.
Malformed bytes report `.error (.doc ...)`; malformed/unsupported `jq` syntax reports
`.error (.query ...)`; runtime errors stay inside `.ok outcome` with prior outputs intact. -/
def queryJqOnRfcBytes (filterSrc : String) (docBytes : Bytes)
    (env : Jq.Env Json.Tree.Rfc := Jq.Env.empty) :
    Except JqStageError (Jq.Outcome Json.Tree.Rfc) := do
  let doc ← (parseRfcBytes docBytes).mapError JqStageError.doc
  let compiled ← (Jq.compile filterSrc).mapError JqStageError.query
  .ok (Jq.runCompiled compiled doc env)

/-- Decode RFC 8259 bytes as `JsonWire.Ast JsonWire.Decimal`, parse a `jq` filter,
and evaluate it. -/
def queryJqOnWireBytes (filterSrc : String) (docBytes : Bytes)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    Except JqStageError (Jq.Outcome (JsonWire.Ast JsonWire.Decimal)) := do
  let doc ← (parseWireBytes docBytes).mapError JqStageError.doc
  let compiled ← (Jq.compile filterSrc).mapError JqStageError.query
  .ok (Jq.runCompiled compiled doc env)

/-- Decode UTF-8 bytes as `Lean.Json`, parse a `jq` filter, and evaluate it. -/
def queryJqOnLeanJsonBytes (filterSrc : String) (docBytes : ByteArray)
    (env : Jq.Env Lean.Json := Jq.Env.empty) :
    Except JqStageError (Jq.Outcome Lean.Json) := do
  let doc ← (parseLeanJsonBytes docBytes).mapError JqStageError.doc
  let compiled ← (Jq.compile filterSrc).mapError JqStageError.query
  .ok (Jq.runCompiled compiled doc env)

/-- Parse `Lean.Json` from text, parse a `jq` filter, and evaluate it. -/
def queryJqOnLeanJsonStr (filterSrc : String) (docText : String)
    (env : Jq.Env Lean.Json := Jq.Env.empty) :
    Except JqStageError (Jq.Outcome Lean.Json) := do
  let doc ← (parseLeanJsonStr docText).mapError JqStageError.doc
  let compiled ← (Jq.compile filterSrc).mapError JqStageError.query
  .ok (Jq.runCompiled compiled doc env)

/-! ## Unified singular `JsonPathProfile` query APIs over wire JSON bytes -/

/-- Decode RFC 8259 bytes as `JsonWire.Ast`, admit a decoded RFC 9535 singular query,
and resolve it. -/
def queryRfc9535SingularOnWireBytes (docBytes : Bytes) (q : JsonPathProfile.Rfc9535.Query) :
    Except SingularPathError (Option (JsonWire.Ast JsonWire.Decimal)) := do
  let doc ← (parseWireBytes docBytes).mapError SingularPathError.doc
  let path ← (JsonPathProfile.Rfc9535.lower q).mapError SingularPathError.rfc9535Admission
  (JsonPathProfile.resolve doc path).mapError SingularPathError.lookup

/-- Decode RFC 8259 bytes as `JsonWire.Ast`, admit a decoded SQLite single-path read,
and resolve it. -/
def querySqliteSingularOnWireBytes (docBytes : Bytes) (p : JsonPathProfile.SQLite.Path) :
    Except SingularPathError (Option (JsonWire.Ast JsonWire.Decimal)) := do
  let doc ← (parseWireBytes docBytes).mapError SingularPathError.doc
  let path ← (JsonPathProfile.SQLite.lowerRead p).mapError SingularPathError.sqliteAdmission
  (JsonPathProfile.resolve doc path).mapError SingularPathError.lookup

end Silmaril.Formats.JsonQuery

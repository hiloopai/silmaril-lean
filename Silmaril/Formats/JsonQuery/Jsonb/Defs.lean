module

public import Silmaril.Formats.JsonQuery.SqlitePath.Defs
public import Silmaril.Formats.Sqlite.JsonPath.Parse.Defs
public import Silmaril.Formats.Sqlite.Jsonb.Defs
public import Silmaril.Formats.Sqlite.Jsonb.Json.Defs

/-!
# SQLite JSONB Query Integration (`Silmaril.Formats.JsonQuery.Jsonb`)

Provides reusable RFC 6901, SQLite 3.54.1 JSON path (parsed AST and text), and
`jq` 1.8.1 core query APIs over both SQLite 3.54.1 JSONB (`Sqlite.Jsonb.Node`
and raw JSONB `Bytes`) and RFC 8259 JSON text bytes.

## Design invariants

1. **Stage separation**:
   * `JsonbDocError.decode`: malformed SQLite 3.54.1 JSONB wire bytes
     (`Sqlite.Jsonb.DecodeError`).
   * `JsonbDocError.convert`: structurally valid SQLite JSONB outside the RFC 8259
     scalar-Unicode domain (JSON5 tags `int5`/`float5`/`text5`, non-UTF-8 `textRaw`,
     or non-RFC numeric lexemes such as leading-zero `int` `"00"`).
   * Query parse errors (`PointerQueryError`, `Sqlite.JsonPath.PathError`,
     `Jq.ParseError`) are never conflated with document decode/conversion errors
     or evaluation misses/errors.
2. **Decode-then-query semantic reference**:
   JSONB blobs are strictly decoded via `Sqlite.Jsonb.decode` into `Sqlite.Jsonb.Node`,
   converted via `nodeToWireAst` into `JsonWire.Ast JsonWire.Decimal` (preserving
   object member order and duplicate keys), and queried by the same RFC 6901,
   SQLite JSON path, and `jq` evaluators used on RFC 8259 JSON.
3. **JSON → JSONB encoding**:
   `wireAstToJsonbNode` and `encodeWireAstToJsonb` encode any `JsonWire.Ast JsonWire.Decimal`
   to canonical SQLite 3.54.1 JSONB bytes (`JSONB_TEXT` when unescaped, `JSONB_TEXTJ`
   when escaped, `JSONB_INT` / `JSONB_FLOAT` for numbers).
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Jsonb

open Silmaril.Formats
open Silmaril.Formats.JsonQuery

/-! ## Structured error types -/

/-- Errors converting a decoded SQLite 3.54.1 `Jsonb.Node` into an RFC 8259
`JsonWire.Ast JsonWire.Decimal`. -/
inductive JsonbConvertError where
  /-- JSON5 hexadecimal integer (`JSONB_INT5`) is outside RFC 8259 JSON. -/
  | unsupportedJson5Int (payload : Bytes)
  /-- JSON5 non-RFC float (`JSONB_FLOAT5`, e.g. `.5` or `1.`) is outside RFC 8259 JSON. -/
  | unsupportedJson5Float (payload : Bytes)
  /-- JSON5 escaped string (`JSONB_TEXT5`, e.g. `\'` or `\x41`) is outside RFC 8259 JSON. -/
  | unsupportedJson5Text (payload : Bytes)
  /-- Raw text payload (`JSONB_TEXT` or `JSONB_TEXTRAW`) is not valid strict UTF-8. -/
  | invalidUtf8 (error : JsonPointer.Utf8Error)
  /-- `JSONB_INT` / `JSONB_FLOAT` payload is not a valid RFC 8259 number (e.g. `"00"`). -/
  | invalidJsonNumber (payload : Bytes)
  /-- `JSONB_TEXTJ` payload is not a valid RFC 8259 escaped string body. -/
  | invalidJsonString (payload : Bytes)
  deriving DecidableEq

/-- Document-stage errors when reading SQLite JSONB bytes into `JsonWire.Ast`. -/
inductive JsonbDocError where
  | decode (error : Sqlite.Jsonb.DecodeError)
  | convert (error : JsonbConvertError)
  deriving DecidableEq

/-- Staged errors for RFC 6901 JSON Pointer evaluation on JSONB. -/
inductive JsonbPointerError where
  | doc (error : JsonbDocError)
  | query (error : PointerQueryError)
  | resolve (error : JsonPointer.ResolveError)
  deriving DecidableEq

/-- Staged errors for string SQLite JSON path evaluation on JSONB. -/
inductive JsonbSqlitePathError where
  | doc (error : JsonbDocError)
  | query (error : Sqlite.JsonPath.PathError)
  deriving DecidableEq

/-- Staged errors for string SQLite JSON path evaluation on RFC 8259 JSON bytes. -/
inductive SqlitePathTextError where
  | doc (error : JsonDocError)
  | query (error : Sqlite.JsonPath.PathError)
  deriving DecidableEq, Repr

/-- Pre-evaluation errors for `jq` queries on JSONB.
Runtime `Jq.EvalError` values remain inside `Jq.Outcome.error?` with prior outputs intact. -/
inductive JsonbJqError where
  | doc (error : JsonbDocError)
  | query (error : Jq.ParseError)
  deriving DecidableEq

/-! ## Semantic bridge: `Sqlite.Jsonb.Node` ↔ `JsonWire.Ast JsonWire.Decimal` -/

/-- Decode a JSONB text payload (`TextKind` + raw bytes) to UTF-16 `JsonWire.Units`. -/
def jsonbTextToUnits (kind : Sqlite.Jsonb.TextKind) (payload : Bytes) :
    Except JsonbConvertError JsonWire.Units :=
  match kind with
  | .text | .textRaw =>
    match JsonPointer.Utf8.decode payload.data with
    | .ok s => .ok (JsonWire.stringUnits s)
    | .error e => .error (.invalidUtf8 e)
  | .textJ =>
    let quoted := Bytes.ofList (0x22 :: payload.toList ++ [0x22])
    match JsonWire.parse? quoted with
    | some (.scalar (some (.string us))) => .ok us
    | _ => .error (.invalidJsonString payload)
  | .text5 => .error (.unsupportedJson5Text payload)

/-- Decode a `JSONB_INT` or `JSONB_FLOAT` payload via the exact RFC 8259 number parser. -/
def jsonbNumberToDecimal (payload : Bytes) : Except JsonbConvertError JsonWire.Decimal :=
  match JsonWire.parse? payload with
  | some (.scalar (some (.number d))) => .ok d
  | _ => .error (.invalidJsonNumber payload)

mutual
  /-- Convert a decoded SQLite 3.54.1 `Jsonb.Node` into `JsonWire.Ast JsonWire.Decimal`,
  preserving object member order and duplicate keys, and rejecting JSON5 / non-RFC
  payloads with explicit `JsonbConvertError` diagnostics. -/
  def nodeToWireAst : Sqlite.Jsonb.Node → Except JsonbConvertError (JsonWire.Ast JsonWire.Decimal)
    | .null => .ok (.scalar none)
    | .bool b => .ok (.scalar (some (.bool b)))
    | .int payload | .float payload => do
      let d ← jsonbNumberToDecimal payload
      .ok (.scalar (some (.number d)))
    | .int5 payload => .error (.unsupportedJson5Int payload)
    | .float5 payload => .error (.unsupportedJson5Float payload)
    | .text kind payload => do
      let us ← jsonbTextToUnits kind payload
      .ok (.scalar (some (.string us)))
    | .array items => do
      let xs ← nodeListToWire items
      .ok (.list xs)
    | .object members => do
      let kvs ← nodeMembersToWire members
      .ok (.map kvs)

  def nodeListToWire :
      List Sqlite.Jsonb.Node → Except JsonbConvertError (JsonWire.Syn JsonWire.Decimal .arr)
    | [] => .ok .nil
    | x :: xs => do
      let x' ← nodeToWireAst x
      let xs' ← nodeListToWire xs
      .ok (.cons x' xs')

  def nodeMembersToWire :
      List (Sqlite.Jsonb.Key × Sqlite.Jsonb.Node) →
        Except JsonbConvertError (JsonWire.Syn JsonWire.Decimal .obj)
    | [] => .ok .objNil
    | (k, v) :: rest => do
      let ku ← jsonbTextToUnits k.kind k.payload
      let v' ← nodeToWireAst v
      let rest' ← nodeMembersToWire rest
      .ok (.objCons ku v' rest')
end

/-- Strip surrounding ASCII double quotes (`0x22`) from an RFC 8259 JSON string encoding. -/
def stripOuterQuotes (bs : List UInt8) : List UInt8 :=
  match bs with
  | 0x22 :: rest =>
    match rest.reverse with
    | 0x22 :: revInner => revInner.reverse
    | _ => bs
  | _ => bs

/-- Encode UTF-16 `JsonWire.Units` as a canonical JSONB `(TextKind, Bytes)` pair:
uses `JSONB_TEXT` when the RFC 8259 string body has no escapes, else `JSONB_TEXTJ`. -/
def unitsToJsonbText (us : JsonWire.Units) : Sqlite.Jsonb.TextKind × Bytes :=
  let encoded := (JsonWire.encode (.scalar (some (.string us)))).toList
  let body := stripOuterQuotes encoded
  if Sqlite.Jsonb.validTextPayload body then
    (.text, Bytes.ofList body)
  else
    (.textJ, Bytes.ofList body)

/-- Encode UTF-16 `JsonWire.Units` as a `Sqlite.Jsonb.Key`. -/
def unitsToJsonbKey (us : JsonWire.Units) : Sqlite.Jsonb.Key :=
  let (kind, payload) := unitsToJsonbText us
  ⟨kind, payload⟩

/-- Encode a `JsonWire.Decimal` as a `JSONB_INT` or `JSONB_FLOAT` node. -/
def decimalToJsonbNode (d : JsonWire.Decimal) : Sqlite.Jsonb.Node :=
  let bs := JsonWire.encode (.scalar (some (.number d)))
  let isFloat := bs.toList.any fun b => b == 0x2e || b == 0x65 || b == 0x45
  if isFloat then .float bs else .int bs

mutual
  /-- Encode a `JsonWire.Ast JsonWire.Decimal` into a `Sqlite.Jsonb.Node`, preserving
  array order, object member order, and duplicate keys. -/
  def wireAstToJsonbNode : JsonWire.Ast JsonWire.Decimal → Sqlite.Jsonb.Node
    | .scalar none => .null
    | .scalar (some (.bool b)) => .bool b
    | .scalar (some (.number d)) => decimalToJsonbNode d
    | .scalar (some (.string us)) =>
      let (kind, payload) := unitsToJsonbText us
      .text kind payload
    | .list xs => .array (wireListToJsonb xs)
    | .map xs => .object (wireMapToJsonb xs)

  def wireListToJsonb : JsonWire.Syn JsonWire.Decimal .arr → List Sqlite.Jsonb.Node
    | .nil => []
    | .cons x xs => wireAstToJsonbNode x :: wireListToJsonb xs

  def wireMapToJsonb :
      JsonWire.Syn JsonWire.Decimal .obj → List (Sqlite.Jsonb.Key × Sqlite.Jsonb.Node)
    | .objNil => []
    | .objCons k v xs => (unitsToJsonbKey k, wireAstToJsonbNode v) :: wireMapToJsonb xs
end

/-- Encode a `JsonWire.Ast JsonWire.Decimal` to canonical SQLite 3.54.1 JSONB bytes. -/
def encodeWireAstToJsonb (a : JsonWire.Ast JsonWire.Decimal) : Bytes :=
  Sqlite.Jsonb.encode (wireAstToJsonbNode a)

/-! ## Decode-then-query JSONB helpers -/

/-- Strictly decode SQLite 3.54.1 JSONB bytes (accepting valid non-minimal headers)
and convert to `JsonWire.Ast JsonWire.Decimal`. -/
def decodeJsonbToWireAst (bytes : Bytes) :
    Except JsonbDocError (JsonWire.Ast JsonWire.Decimal) := do
  let node ← (Sqlite.Jsonb.decode bytes).mapError JsonbDocError.decode
  (nodeToWireAst node).mapError JsonbDocError.convert

/-- Canonically decode SQLite 3.54.1 JSONB bytes (rejecting non-minimal headers)
and convert to `JsonWire.Ast JsonWire.Decimal`. -/
def decodeCanonicalJsonbToWireAst (bytes : Bytes) :
    Except JsonbDocError (JsonWire.Ast JsonWire.Decimal) := do
  let node ← (Sqlite.Jsonb.decodeCanonical bytes).mapError JsonbDocError.decode
  (nodeToWireAst node).mapError JsonbDocError.convert

/-! ## Unified RFC 6901 JSON Pointer APIs on SQLite JSONB -/

/-- Evaluate a parsed RFC 6901 `JsonPointer` on a `Sqlite.Jsonb.Node`. -/
def queryPointerOnJsonbNode (n : Sqlite.Jsonb.Node) (ptr : JsonPointer.JsonPointer) :
    Except JsonbPointerError (JsonWire.Ast JsonWire.Decimal) := do
  let ast ← (nodeToWireAst n).mapError (fun e => JsonbPointerError.doc (.convert e))
  (queryPointer ast ptr).mapError JsonbPointerError.resolve

/-- Decode SQLite JSONB bytes and evaluate a parsed RFC 6901 `JsonPointer`. -/
def queryPointerOnJsonbBytes (bytes : Bytes) (ptr : JsonPointer.JsonPointer) :
    Except JsonbPointerError (JsonWire.Ast JsonWire.Decimal) := do
  let ast ← (decodeJsonbToWireAst bytes).mapError JsonbPointerError.doc
  (queryPointer ast ptr).mapError JsonbPointerError.resolve

/-- Decode SQLite JSONB bytes, parse a plain RFC 6901 §3 pointer string, and evaluate it. -/
def queryPointerStrOnJsonbBytes (bytes : Bytes) (ptrStr : String) :
    Except JsonbPointerError (JsonWire.Ast JsonWire.Decimal) := do
  let ast ← (decodeJsonbToWireAst bytes).mapError JsonbPointerError.doc
  let ptr ← (JsonPointer.parse ptrStr).mapError (fun e => JsonbPointerError.query (.plain e))
  (queryPointer ast ptr).mapError JsonbPointerError.resolve

/-- Decode SQLite JSONB bytes, parse an RFC 6901 §6 URI fragment (`#...`), and evaluate it. -/
def queryPointerUriFragmentOnJsonbBytes (bytes : Bytes) (fragment : String) :
    Except JsonbPointerError (JsonWire.Ast JsonWire.Decimal) := do
  let ast ← (decodeJsonbToWireAst bytes).mapError JsonbPointerError.doc
  let ptr ← (JsonPointer.parseUriFragment fragment).mapError
    (fun e => JsonbPointerError.query (.uriFragment e))
  (queryPointer ast ptr).mapError JsonbPointerError.resolve

/-! ## Unified SQLite 3.54.1 JSON Path APIs on JSON and JSONB -/

/-- Decode RFC 8259 JSON bytes, strictly parse a SQLite 3.54.1 JSON path string,
and evaluate it (first-match object semantics). -/
def querySqlitePathStrOnWireBytes (docBytes : Bytes) (pathText : String) :
    Except SqlitePathTextError (Option (JsonWire.Ast JsonWire.Decimal)) := do
  let ast ← (parseWireBytes docBytes).mapError SqlitePathTextError.doc
  let path ← (Sqlite.JsonPath.Parse.parsePath pathText).mapError SqlitePathTextError.query
  .ok (SqlitePath.queryOnWireAst ast path)

/-- Evaluate a parsed `Sqlite.JsonPath.Path` on a `Sqlite.Jsonb.Node`. -/
def querySqlitePathOnJsonbNode (n : Sqlite.Jsonb.Node) (path : Sqlite.JsonPath.Path) :
    Except JsonbConvertError (Option (JsonWire.Ast JsonWire.Decimal)) := do
  let ast ← nodeToWireAst n
  .ok (SqlitePath.queryOnWireAst ast path)

/-- Decode SQLite JSONB bytes and evaluate a parsed `Sqlite.JsonPath.Path`. -/
def querySqlitePathOnJsonbBytes (bytes : Bytes) (path : Sqlite.JsonPath.Path) :
    Except JsonbDocError (Option (JsonWire.Ast JsonWire.Decimal)) := do
  let ast ← decodeJsonbToWireAst bytes
  .ok (SqlitePath.queryOnWireAst ast path)

/-- Decode SQLite JSONB bytes, strictly parse a SQLite 3.54.1 JSON path string,
and evaluate it. -/
def querySqlitePathStrOnJsonbBytes (bytes : Bytes) (pathText : String) :
    Except JsonbSqlitePathError (Option (JsonWire.Ast JsonWire.Decimal)) := do
  let ast ← (decodeJsonbToWireAst bytes).mapError JsonbSqlitePathError.doc
  let path ← (Sqlite.JsonPath.Parse.parsePath pathText).mapError JsonbSqlitePathError.query
  .ok (SqlitePath.queryOnWireAst ast path)

/-! ## Unified `jq` 1.8.1 core APIs on SQLite JSONB -/

/-- Convert a `Sqlite.Jsonb.Node`, compile a `jq` filter, and evaluate it. -/
def queryJqOnJsonbNode (filterSrc : String) (n : Sqlite.Jsonb.Node)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    Except JsonbJqError (Jq.Outcome (JsonWire.Ast JsonWire.Decimal)) := do
  let ast ← (nodeToWireAst n).mapError (fun e => JsonbJqError.doc (.convert e))
  let compiled ← (Jq.compile filterSrc).mapError JsonbJqError.query
  .ok (Jq.runCompiled compiled ast env)

/-- Decode SQLite JSONB bytes, compile a `jq` filter, and evaluate it.
Runtime `Jq.EvalError` stays inside `.ok outcome` with prior emitted outputs preserved. -/
def queryJqOnJsonbBytes (filterSrc : String) (bytes : Bytes)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    Except JsonbJqError (Jq.Outcome (JsonWire.Ast JsonWire.Decimal)) := do
  let ast ← (decodeJsonbToWireAst bytes).mapError JsonbJqError.doc
  let compiled ← (Jq.compile filterSrc).mapError JsonbJqError.query
  .ok (Jq.runCompiled compiled ast env)

/-! ## Faithful `Json.Tree.Rfc` ↔ SQLite JSONB encode/decode/query seam -/

/-- Staged document errors when projecting SQLite 3.54.1 JSONB bytes into `Json.Tree.Rfc`
via `Sqlite.Jsonb.decode` + `Sqlite.Jsonb.Json.toJsonTree?`.
Keeps malformed JSONB wire decoding (`decode`) strictly distinct from projection failure
(`projectionFailed`, e.g., JSON5 tags `int5`/`float5`/`text5` where `toJsonTree?` returns `none`). -/
inductive JsonbRfcDocError where
  | decode (error : Sqlite.Jsonb.DecodeError)
  | projectionFailed
  deriving DecidableEq, Repr

/-- Staged errors for RFC 6901 queries on JSONB via `Json.Tree.Rfc`. -/
inductive JsonbRfcPointerError where
  | doc (error : JsonbRfcDocError)
  | query (error : PointerQueryError)
  | resolve (error : JsonPointer.ResolveError)
  deriving DecidableEq, Repr

/-- Staged errors for string SQLite JSON path queries on JSONB via `Json.Tree.Rfc`. -/
inductive JsonbRfcSqlitePathError where
  | doc (error : JsonbRfcDocError)
  | query (error : Sqlite.JsonPath.PathError)
  deriving DecidableEq, Repr

/-- Pre-evaluation staged errors for `jq` 1.8.1 queries on JSONB via `Json.Tree.Rfc`.
Runtime `Jq.EvalError` values remain inside `Jq.Outcome.error?` with prior outputs preserved. -/
inductive JsonbRfcJqError where
  | doc (error : JsonbRfcDocError)
  | query (error : Jq.ParseError)
  deriving DecidableEq, Repr

/-- Encode a `Json.Tree.Rfc` to canonical SQLite 3.54.1 JSONB bytes via
`Sqlite.Jsonb.Json.ofJsonTree`. -/
def encodeRfcTreeToJsonb (t : Json.Tree.Rfc) : Bytes :=
  Sqlite.Jsonb.encode (Sqlite.Jsonb.Json.ofJsonTree t)

/-- Strictly decode SQLite 3.54.1 JSONB bytes and project to `Json.Tree.Rfc`,
keeping JSONB wire decode failures distinct from `toJsonTree?` projection failures. -/
def decodeJsonbToRfcTree (bytes : Bytes) : Except JsonbRfcDocError Json.Tree.Rfc := do
  let node ← (Sqlite.Jsonb.decode bytes).mapError JsonbRfcDocError.decode
  match Sqlite.Jsonb.Json.toJsonTree? node with
  | some t => .ok t
  | none => .error .projectionFailed

/-- Decode SQLite 3.54.1 JSONB bytes into `Json.Tree.Rfc` and evaluate an RFC 6901 pointer,
preserving decode failure, projection failure, and `JsonPointer.ResolveError` separately. -/
def queryPointerOnJsonbBytesRfc (bytes : Bytes) (ptr : JsonPointer.JsonPointer) :
    Except JsonbRfcPointerError Json.Tree.Rfc := do
  let t ← (decodeJsonbToRfcTree bytes).mapError JsonbRfcPointerError.doc
  (queryPointer t ptr).mapError JsonbRfcPointerError.resolve

/-- Decode SQLite 3.54.1 JSONB bytes into `Json.Tree.Rfc`, parse a plain RFC 6901 §3
pointer string, and evaluate it. -/
def queryPointerStrOnJsonbBytesRfc (bytes : Bytes) (ptrStr : String) :
    Except JsonbRfcPointerError Json.Tree.Rfc := do
  let t ← (decodeJsonbToRfcTree bytes).mapError JsonbRfcPointerError.doc
  let ptr ← (JsonPointer.parse ptrStr).mapError (fun e => JsonbRfcPointerError.query (.plain e))
  (queryPointer t ptr).mapError JsonbRfcPointerError.resolve

/-- Decode SQLite 3.54.1 JSONB bytes into `Json.Tree.Rfc` and evaluate a parsed
SQLite 3.54.1 JSON path (`none` = miss, `some (.scalar none)` = present JSON `null`). -/
def querySqlitePathOnJsonbBytesRfc (bytes : Bytes) (path : Sqlite.JsonPath.Path) :
    Except JsonbRfcDocError (Option Json.Tree.Rfc) := do
  let t ← decodeJsonbToRfcTree bytes
  .ok (SqlitePath.queryOnRfcTree t path)

/-- Decode SQLite 3.54.1 JSONB bytes into `Json.Tree.Rfc`, strictly parse a SQLite 3.54.1
JSON path string, and evaluate it. -/
def querySqlitePathStrOnJsonbBytesRfc (bytes : Bytes) (pathText : String) :
    Except JsonbRfcSqlitePathError (Option Json.Tree.Rfc) := do
  let t ← (decodeJsonbToRfcTree bytes).mapError JsonbRfcSqlitePathError.doc
  let path ← (Sqlite.JsonPath.Parse.parsePath pathText).mapError JsonbRfcSqlitePathError.query
  .ok (SqlitePath.queryOnRfcTree t path)

/-- Decode SQLite 3.54.1 JSONB bytes into `Json.Tree.Rfc`, compile a `jq` 1.8.1 filter,
and evaluate it. -/
def queryJqOnJsonbBytesRfc (filterSrc : String) (bytes : Bytes)
    (env : Jq.Env Json.Tree.Rfc := Jq.Env.empty) :
    Except JsonbRfcJqError (Jq.Outcome Json.Tree.Rfc) := do
  let t ← (decodeJsonbToRfcTree bytes).mapError JsonbRfcJqError.doc
  let compiled ← (Jq.compile filterSrc).mapError JsonbRfcJqError.query
  .ok (Jq.runCompiled compiled t env)

/-- Convenience `Option`-returning projection (use `decodeJsonbToRfcTree` when wire
decode errors must stay distinct from projection failures). -/
def decodeJsonbToRfcTree? (bytes : Bytes) : Option Json.Tree.Rfc :=
  (Sqlite.Jsonb.decode? bytes).bind Sqlite.Jsonb.Json.toJsonTree?

/-- Decode SQLite 3.54.1 JSONB bytes as `Json.Tree.Rfc` and evaluate an RFC 6901 pointer. -/
def queryPointerOnJsonbBytesRfc? (bytes : Bytes) (ptr : JsonPointer.JsonPointer) :
    Option (Except JsonPointer.ResolveError Json.Tree.Rfc) :=
  (decodeJsonbToRfcTree? bytes).map fun t => queryPointer t ptr

/-- Decode SQLite 3.54.1 JSONB bytes as `Json.Tree.Rfc` and evaluate a SQLite JSON path. -/
def querySqlitePathOnJsonbBytesRfc? (bytes : Bytes) (path : Sqlite.JsonPath.Path) :
    Option (Option Json.Tree.Rfc) :=
  (decodeJsonbToRfcTree? bytes).map fun t => SqlitePath.queryOnRfcTree t path

/-- Decode SQLite 3.54.1 JSONB bytes as `Json.Tree.Rfc` and evaluate a `jq` 1.8.1 filter. -/
def queryJqOnJsonbBytesRfc? (filterSrc : String) (bytes : Bytes)
    (env : Jq.Env Json.Tree.Rfc := Jq.Env.empty) :
    Option (Except Jq.ParseError (Jq.Outcome Json.Tree.Rfc)) :=
  (decodeJsonbToRfcTree? bytes).map fun t => queryJqStr filterSrc t env

end Silmaril.Formats.JsonQuery.Jsonb

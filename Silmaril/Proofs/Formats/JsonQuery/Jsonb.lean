module

public import Silmaril.Formats.JsonQuery.Jsonb.Defs
public import Silmaril.Formats.JsonQuery.SqlitePath.Thms
public import Silmaril.Formats.Sqlite.JsonPath.Parse.Thms
public import Silmaril.Formats.Sqlite.Jsonb.Thms
public import Silmaril.Formats.Sqlite.Jsonb.Json.Thms

/-!
# Proofs for `Silmaril.Formats.JsonQuery.Jsonb`

Proves:
1. Encode/decode/query commutation on well-formed `Sqlite.Jsonb.Node`s via `Jsonb.decode_encode`.
2. Canonical re-encoding invariance across all three query languages (RFC 6901,
   SQLite 3.54.1 JSON path, `jq` 1.8.1) via `Jsonb.decode_encode_idempotent`,
   showing non-minimal and canonical JSONB blobs yield identical query results.
3. JSON ↔ JSONB semantic correspondence (no byte equality required): whenever
   `decodeJsonbToWireAst jbBytes = .ok ast`, querying `jbBytes` agrees with querying
   `JsonWire.encode ast` across RFC 6901, SQLite JSON path (strict & lazy), and `jq`.
4. Four-way cross-query correspondence on JSONB bytes.
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonQuery.Jsonb

open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.Jsonb

/-! ## 1. Encode / decode / query commutation on well-formed `Sqlite.Jsonb.Node` -/

theorem decodeJsonbToWireAst_encode {n : Sqlite.Jsonb.Node}
    (hwf : n.WellFormed Sqlite.Jsonb.maxDepth) :
    decodeJsonbToWireAst (Sqlite.Jsonb.encode n) =
      (nodeToWireAst n).mapError JsonbDocError.convert := by
  simp [decodeJsonbToWireAst, Sqlite.Jsonb.decode_encode hwf, bind, Except.bind, Except.mapError]

theorem queryPointerOnJsonbBytes_encode {n : Sqlite.Jsonb.Node}
    (hwf : n.WellFormed Sqlite.Jsonb.maxDepth) (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytes (Sqlite.Jsonb.encode n) ptr =
      queryPointerOnJsonbNode n ptr := by
  simp only [queryPointerOnJsonbBytes, queryPointerOnJsonbNode, decodeJsonbToWireAst_encode hwf,
    bind, Except.bind, Except.mapError]
  cases nodeToWireAst n <;> rfl

theorem querySqlitePathOnJsonbBytes_encode {n : Sqlite.Jsonb.Node}
    (hwf : n.WellFormed Sqlite.Jsonb.maxDepth) (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytes (Sqlite.Jsonb.encode n) path =
      (querySqlitePathOnJsonbNode n path).mapError JsonbDocError.convert := by
  simp only [querySqlitePathOnJsonbBytes, querySqlitePathOnJsonbNode,
    decodeJsonbToWireAst_encode hwf, bind, Except.bind, Except.mapError]
  cases nodeToWireAst n <;> rfl

theorem queryJqOnJsonbBytes_encode (filterSrc : String) {n : Sqlite.Jsonb.Node}
    (hwf : n.WellFormed Sqlite.Jsonb.maxDepth)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    queryJqOnJsonbBytes filterSrc (Sqlite.Jsonb.encode n) env =
      queryJqOnJsonbNode filterSrc n env := by
  simp only [queryJqOnJsonbBytes, queryJqOnJsonbNode, decodeJsonbToWireAst_encode hwf,
    bind, Except.bind, Except.mapError]
  cases nodeToWireAst n <;> rfl

/-! ## 2. Canonical re-encoding invariance (non-minimal vs. canonical JSONB blobs) -/

theorem decodeJsonbToWireAst_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) :
    decodeJsonbToWireAst (Sqlite.Jsonb.encode n) = decodeJsonbToWireAst bytes := by
  have hid : Sqlite.Jsonb.decode (Sqlite.Jsonb.encode n) = .ok n :=
    (Sqlite.Jsonb.decode_encode_idempotent hd).1
  simp [decodeJsonbToWireAst, hd, hid]

theorem queryPointerOnJsonbBytes_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytes (Sqlite.Jsonb.encode n) ptr =
      queryPointerOnJsonbBytes bytes ptr := by
  simp [queryPointerOnJsonbBytes, decodeJsonbToWireAst_reencode hd]

theorem queryPointerStrOnJsonbBytes_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) (ptrStr : String) :
    queryPointerStrOnJsonbBytes (Sqlite.Jsonb.encode n) ptrStr =
      queryPointerStrOnJsonbBytes bytes ptrStr := by
  simp [queryPointerStrOnJsonbBytes, decodeJsonbToWireAst_reencode hd]

theorem querySqlitePathOnJsonbBytes_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytes (Sqlite.Jsonb.encode n) path =
      querySqlitePathOnJsonbBytes bytes path := by
  simp [querySqlitePathOnJsonbBytes, decodeJsonbToWireAst_reencode hd]

theorem querySqlitePathStrOnJsonbBytes_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) (pathText : String) :
    querySqlitePathStrOnJsonbBytes (Sqlite.Jsonb.encode n) pathText =
      querySqlitePathStrOnJsonbBytes bytes pathText := by
  simp [querySqlitePathStrOnJsonbBytes, decodeJsonbToWireAst_reencode hd]

theorem queryJqOnJsonbBytes_reencode (filterSrc : String) {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    queryJqOnJsonbBytes filterSrc (Sqlite.Jsonb.encode n) env =
      queryJqOnJsonbBytes filterSrc bytes env := by
  simp [queryJqOnJsonbBytes, decodeJsonbToWireAst_reencode hd]

/-! ## 3. JSON ↔ JSONB semantic correspondence (independent of wire byte equality) -/

theorem queryPointerOnJsonbBytes_of_decode {jbBytes : Bytes}
    {ast : JsonWire.Ast JsonWire.Decimal}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast) (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytes jbBytes ptr =
      (queryPointer ast ptr).mapError JsonbPointerError.resolve := by
  simp [queryPointerOnJsonbBytes, hd, bind, Except.bind, Except.mapError]

theorem querySqlitePathOnJsonbBytes_of_decode {jbBytes : Bytes}
    {ast : JsonWire.Ast JsonWire.Decimal}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast) (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytes jbBytes path =
      .ok (SqlitePath.queryOnWireAst ast path) := by
  simp [querySqlitePathOnJsonbBytes, hd, bind, Except.bind]

theorem querySqlitePathStrOnJsonbBytes_of_decode_parse {jbBytes : Bytes}
    {ast : JsonWire.Ast JsonWire.Decimal} {pathText : String} {path : Sqlite.JsonPath.Path}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast)
    (hp : Sqlite.JsonPath.Parse.parsePath pathText = .ok path) :
    querySqlitePathStrOnJsonbBytes jbBytes pathText =
      .ok (SqlitePath.queryOnWireAst ast path) ∧
    querySqlitePathStrOnWireBytes (JsonWire.encode ast) pathText =
      .ok (SqlitePath.queryOnWireAst ast path) ∧
    Sqlite.JsonPath.Parse.resolveTextLazyBy JsonWire.stringUnits ast pathText =
      .ok (SqlitePath.queryOnWireAst ast path) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [querySqlitePathStrOnJsonbBytes, hd, hp, bind, Except.bind, Except.mapError]
  · simp [querySqlitePathStrOnWireBytes, parseWireBytes_encode, hp, bind, Except.bind,
      Except.mapError]
  · exact Sqlite.JsonPath.Parse.resolveTextLazyBy_eq_resolveBy_of_parsePath
      JsonWire.stringUnits ast hp

theorem queryJqOnJsonbBytes_of_decode (filterSrc : String) {jbBytes : Bytes}
    {ast : JsonWire.Ast JsonWire.Decimal}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    queryJqOnJsonbBytes filterSrc jbBytes env =
      (queryJqStr filterSrc ast env).mapError JsonbJqError.query := by
  simp only [queryJqOnJsonbBytes, queryJqStr, Jq.run, hd, bind, Except.bind, Except.mapError]
  cases Jq.compile filterSrc <;> rfl

/-! ## 4. Four-way cross-query correspondence on JSONB bytes -/

theorem four_way_on_jsonbBytes {jbBytes : Bytes}
    {ast target : JsonWire.Ast JsonWire.Decimal} {path : JsonPath}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast)
    (hsc : AllKeysScalarUnicode ast)
    (hreach : JsonWire.Path.Reaches ast path target)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    querySqlitePathOnJsonbBytes jbBytes (Sqlite.JsonPath.Path.ofJsonPath path) = .ok (some target) ∧
    queryPointerOnJsonbBytes jbBytes (jsonPathToPointer path) = .ok target ∧
    Jq.eval env (jsonPathToJqExpr path) ast = Jq.Outcome.pure target ∧
    SqlitePath.queryOnWireBytes (JsonWire.encode ast) (Sqlite.JsonPath.Path.ofJsonPath path) =
      .ok (some target) ∧
    queryPointerOnWireBytes (JsonWire.encode ast) (jsonPathToPointer path) = .ok target := by
  obtain ⟨hsql, _, hptr, hjq⟩ := SqlitePath.four_way_of_wirePath_reaches hsc hreach env
  refine ⟨?_, ?_, hjq, ?_, ?_⟩
  · rw [querySqlitePathOnJsonbBytes_of_decode hd, hsql]
  · rw [queryPointerOnJsonbBytes_of_decode hd, queryPointer, hptr]; rfl
  · rw [SqlitePath.queryOnWireBytes_encode, hsql]
  · rw [queryPointerOnWireBytes_encode, queryPointer, hptr]; rfl

/-! ## 5. End-to-end `Json.Tree.Rfc` → JSONB encode → decode → query correspondence -/

theorem decodeJsonbToRfcTree_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32) :
    decodeJsonbToRfcTree (encodeRfcTreeToJsonb t) = .ok t := by
  have hdec := (Sqlite.Jsonb.Json.decode_encode_ofJsonTree hd hsz).1
  simp [decodeJsonbToRfcTree, encodeRfcTreeToJsonb, hdec, Sqlite.Jsonb.Json.toJsonTree?_ofJsonTree,
    bind, Except.bind, Except.mapError]

theorem queryPointerOnJsonbBytesRfc_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytesRfc (encodeRfcTreeToJsonb t) ptr =
      (queryPointer t ptr).mapError JsonbRfcPointerError.resolve := by
  simp [queryPointerOnJsonbBytesRfc, decodeJsonbToRfcTree_encodeRfcTreeToJsonb hd hsz,
    bind, Except.bind, Except.mapError]

theorem querySqlitePathOnJsonbBytesRfc_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytesRfc (encodeRfcTreeToJsonb t) path =
      .ok (SqlitePath.queryOnRfcTree t path) := by
  simp [querySqlitePathOnJsonbBytesRfc, decodeJsonbToRfcTree_encodeRfcTreeToJsonb hd hsz,
    bind, Except.bind]

theorem queryJqOnJsonbBytesRfc_encodeRfcTreeToJsonb (filterSrc : String) {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (env : Jq.Env Json.Tree.Rfc) :
    queryJqOnJsonbBytesRfc filterSrc (encodeRfcTreeToJsonb t) env =
      (queryJqStr filterSrc t env).mapError JsonbRfcJqError.query := by
  simp only [queryJqOnJsonbBytesRfc, queryJqStr, Jq.run,
    decodeJsonbToRfcTree_encodeRfcTreeToJsonb hd hsz, bind, Except.bind, Except.mapError]
  cases Jq.compile filterSrc <;> rfl

theorem decodeJsonbToRfcTree?_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32) :
    decodeJsonbToRfcTree? (encodeRfcTreeToJsonb t) = some t :=
  (Sqlite.Jsonb.Json.decode_encode_ofJsonTree hd hsz).2

theorem queryPointerOnJsonbBytesRfc?_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytesRfc? (encodeRfcTreeToJsonb t) ptr =
      some (queryPointer t ptr) := by
  simp [queryPointerOnJsonbBytesRfc?, decodeJsonbToRfcTree?_encodeRfcTreeToJsonb hd hsz]

theorem querySqlitePathOnJsonbBytesRfc?_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytesRfc? (encodeRfcTreeToJsonb t) path =
      some (SqlitePath.queryOnRfcTree t path) := by
  simp [querySqlitePathOnJsonbBytesRfc?, decodeJsonbToRfcTree?_encodeRfcTreeToJsonb hd hsz]

theorem queryJqOnJsonbBytesRfc?_encodeRfcTreeToJsonb (filterSrc : String) {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (env : Jq.Env Json.Tree.Rfc) :
    queryJqOnJsonbBytesRfc? filterSrc (encodeRfcTreeToJsonb t) env =
      some (queryJqStr filterSrc t env) := by
  simp [queryJqOnJsonbBytesRfc?, decodeJsonbToRfcTree?_encodeRfcTreeToJsonb hd hsz]

end Silmaril.Proofs.Formats.JsonQuery.Jsonb

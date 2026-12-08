module

public import Silmaril.Formats.JsonQuery.Jsonb.Defs
public import Silmaril.Formats.JsonQuery.SqlitePath.Thms
public import Silmaril.Formats.Sqlite.JsonPath.Parse.Thms
public import Silmaril.Formats.Sqlite.Jsonb.Thms
public import Silmaril.Formats.Sqlite.Jsonb.Json.Thms
import Silmaril.Proofs.Formats.JsonQuery.Jsonb

/-!
# Theorems for `Silmaril.Formats.JsonQuery.Jsonb`

Public theorem header for SQLite 3.54.1 JSONB query integration. Proofs live in
`Silmaril.Proofs.Formats.JsonQuery.Jsonb`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Jsonb

open Silmaril.Formats
open Silmaril.Formats.JsonQuery

/-! ## Encode / decode / query commutation on well-formed `Sqlite.Jsonb.Node` -/

theorem decodeJsonbToWireAst_encode {n : Sqlite.Jsonb.Node}
    (hwf : n.WellFormed Sqlite.Jsonb.maxDepth) :
    decodeJsonbToWireAst (Sqlite.Jsonb.encode n) =
      (nodeToWireAst n).mapError JsonbDocError.convert :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.decodeJsonbToWireAst_encode hwf

theorem queryPointerOnJsonbBytes_encode {n : Sqlite.Jsonb.Node}
    (hwf : n.WellFormed Sqlite.Jsonb.maxDepth) (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytes (Sqlite.Jsonb.encode n) ptr =
      queryPointerOnJsonbNode n ptr :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryPointerOnJsonbBytes_encode hwf ptr

theorem querySqlitePathOnJsonbBytes_encode {n : Sqlite.Jsonb.Node}
    (hwf : n.WellFormed Sqlite.Jsonb.maxDepth) (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytes (Sqlite.Jsonb.encode n) path =
      (querySqlitePathOnJsonbNode n path).mapError JsonbDocError.convert :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.querySqlitePathOnJsonbBytes_encode hwf path

theorem queryJqOnJsonbBytes_encode (filterSrc : String) {n : Sqlite.Jsonb.Node}
    (hwf : n.WellFormed Sqlite.Jsonb.maxDepth)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    queryJqOnJsonbBytes filterSrc (Sqlite.Jsonb.encode n) env =
      queryJqOnJsonbNode filterSrc n env :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryJqOnJsonbBytes_encode filterSrc hwf env

/-! ## Canonical re-encoding invariance (non-minimal vs. canonical JSONB blobs) -/

theorem decodeJsonbToWireAst_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) :
    decodeJsonbToWireAst (Sqlite.Jsonb.encode n) = decodeJsonbToWireAst bytes :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.decodeJsonbToWireAst_reencode hd

theorem queryPointerOnJsonbBytes_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytes (Sqlite.Jsonb.encode n) ptr =
      queryPointerOnJsonbBytes bytes ptr :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryPointerOnJsonbBytes_reencode hd ptr

theorem queryPointerStrOnJsonbBytes_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) (ptrStr : String) :
    queryPointerStrOnJsonbBytes (Sqlite.Jsonb.encode n) ptrStr =
      queryPointerStrOnJsonbBytes bytes ptrStr :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryPointerStrOnJsonbBytes_reencode hd ptrStr

theorem querySqlitePathOnJsonbBytes_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytes (Sqlite.Jsonb.encode n) path =
      querySqlitePathOnJsonbBytes bytes path :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.querySqlitePathOnJsonbBytes_reencode hd path

theorem querySqlitePathStrOnJsonbBytes_reencode {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n) (pathText : String) :
    querySqlitePathStrOnJsonbBytes (Sqlite.Jsonb.encode n) pathText =
      querySqlitePathStrOnJsonbBytes bytes pathText :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.querySqlitePathStrOnJsonbBytes_reencode hd pathText

theorem queryJqOnJsonbBytes_reencode (filterSrc : String) {bytes : Bytes} {n : Sqlite.Jsonb.Node}
    (hd : Sqlite.Jsonb.decode bytes = .ok n)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    queryJqOnJsonbBytes filterSrc (Sqlite.Jsonb.encode n) env =
      queryJqOnJsonbBytes filterSrc bytes env :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryJqOnJsonbBytes_reencode filterSrc hd env

/-! ## JSON ↔ JSONB semantic correspondence -/

theorem queryPointerOnJsonbBytes_of_decode {jbBytes : Bytes}
    {ast : JsonWire.Ast JsonWire.Decimal}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast) (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytes jbBytes ptr =
      (queryPointer ast ptr).mapError JsonbPointerError.resolve :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryPointerOnJsonbBytes_of_decode hd ptr

theorem querySqlitePathOnJsonbBytes_of_decode {jbBytes : Bytes}
    {ast : JsonWire.Ast JsonWire.Decimal}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast) (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytes jbBytes path =
      .ok (SqlitePath.queryOnWireAst ast path) :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.querySqlitePathOnJsonbBytes_of_decode hd path

theorem querySqlitePathStrOnJsonbBytes_of_decode_parse {jbBytes : Bytes}
    {ast : JsonWire.Ast JsonWire.Decimal} {pathText : String} {path : Sqlite.JsonPath.Path}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast)
    (hp : Sqlite.JsonPath.Parse.parsePath pathText = .ok path) :
    querySqlitePathStrOnJsonbBytes jbBytes pathText =
      .ok (SqlitePath.queryOnWireAst ast path) ∧
    querySqlitePathStrOnWireBytes (JsonWire.encode ast) pathText =
      .ok (SqlitePath.queryOnWireAst ast path) ∧
    Sqlite.JsonPath.Parse.resolveTextLazyBy JsonWire.stringUnits ast pathText =
      .ok (SqlitePath.queryOnWireAst ast path) :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.querySqlitePathStrOnJsonbBytes_of_decode_parse hd hp

theorem queryJqOnJsonbBytes_of_decode (filterSrc : String) {jbBytes : Bytes}
    {ast : JsonWire.Ast JsonWire.Decimal}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    queryJqOnJsonbBytes filterSrc jbBytes env =
      (queryJqStr filterSrc ast env).mapError JsonbJqError.query :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryJqOnJsonbBytes_of_decode filterSrc hd env

/-- Four-way cross-query correspondence across SQLite JSONB bytes and RFC 8259 JSON bytes. -/
theorem four_way_on_jsonbBytes {jbBytes : Bytes}
    {ast target : JsonWire.Ast JsonWire.Decimal} {path : JsonPath}
    (hd : decodeJsonbToWireAst jbBytes = .ok ast)
    (hsc : AllKeysScalarUnicode ast)
    (hreach : JsonWire.Path.Reaches ast path target)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    querySqlitePathOnJsonbBytes jbBytes (Sqlite.JsonPath.Path.ofJsonPath path) = .ok (some target) ∧
    queryPointerOnJsonbBytes jbBytes (jsonPathToPointer path) = .ok target ∧
    Jq.eval env (jsonPathToJqExpr path) ast = Jq.Outcome.pure target ∧
    SqlitePath.queryOnWireBytes (JsonWire.encode ast) (Sqlite.JsonPath.Path.ofJsonPath path) =
      .ok (some target) ∧
    queryPointerOnWireBytes (JsonWire.encode ast) (jsonPathToPointer path) = .ok target :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.four_way_on_jsonbBytes hd hsc hreach env

/-! ## End-to-end `Json.Tree.Rfc` → JSONB encode → decode → query correspondence -/

/-- Staged `Except`-returning encode/decode round-trip on `Json.Tree.Rfc` within
SQLite 3.54.1 depth and `2^32`-byte limits. -/
theorem decodeJsonbToRfcTree_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32) :
    decodeJsonbToRfcTree (encodeRfcTreeToJsonb t) = .ok t :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.decodeJsonbToRfcTree_encodeRfcTreeToJsonb hd hsz

/-- Staged RFC 6901 correspondence across `Json.Tree.Rfc → JSONB bytes → decode → query`. -/
theorem queryPointerOnJsonbBytesRfc_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytesRfc (encodeRfcTreeToJsonb t) ptr =
      (queryPointer t ptr).mapError JsonbRfcPointerError.resolve :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryPointerOnJsonbBytesRfc_encodeRfcTreeToJsonb
    hd hsz ptr

/-- Staged SQLite 3.54.1 JSON path correspondence across `Json.Tree.Rfc → JSONB bytes → decode → query`. -/
theorem querySqlitePathOnJsonbBytesRfc_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytesRfc (encodeRfcTreeToJsonb t) path =
      .ok (SqlitePath.queryOnRfcTree t path) :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.querySqlitePathOnJsonbBytesRfc_encodeRfcTreeToJsonb
    hd hsz path

/-- Staged `jq` 1.8.1 correspondence across `Json.Tree.Rfc → JSONB bytes → decode → query`. -/
theorem queryJqOnJsonbBytesRfc_encodeRfcTreeToJsonb (filterSrc : String) {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (env : Jq.Env Json.Tree.Rfc := Jq.Env.empty) :
    queryJqOnJsonbBytesRfc filterSrc (encodeRfcTreeToJsonb t) env =
      (queryJqStr filterSrc t env).mapError JsonbRfcJqError.query :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryJqOnJsonbBytesRfc_encodeRfcTreeToJsonb
    filterSrc hd hsz env

/-- Encoding any `Json.Tree.Rfc` (within SQLite 3.54.1 depth and `2^32`-byte limits) to
JSONB and decoding back recovers the exact `Json.Tree.Rfc`. -/
theorem decodeJsonbToRfcTree?_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32) :
    decodeJsonbToRfcTree? (encodeRfcTreeToJsonb t) = some t :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.decodeJsonbToRfcTree?_encodeRfcTreeToJsonb hd hsz

/-- End-to-end RFC 6901 correspondence across `Json.Tree.Rfc → JSONB bytes → decode → query`. -/
theorem queryPointerOnJsonbBytesRfc?_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (ptr : JsonPointer.JsonPointer) :
    queryPointerOnJsonbBytesRfc? (encodeRfcTreeToJsonb t) ptr =
      some (queryPointer t ptr) :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryPointerOnJsonbBytesRfc?_encodeRfcTreeToJsonb
    hd hsz ptr

/-- End-to-end SQLite 3.54.1 JSON path correspondence across `Json.Tree.Rfc → JSONB bytes → decode → query`. -/
theorem querySqlitePathOnJsonbBytesRfc?_encodeRfcTreeToJsonb {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (path : Sqlite.JsonPath.Path) :
    querySqlitePathOnJsonbBytesRfc? (encodeRfcTreeToJsonb t) path =
      some (SqlitePath.queryOnRfcTree t path) :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.querySqlitePathOnJsonbBytesRfc?_encodeRfcTreeToJsonb
    hd hsz path

/-- End-to-end `jq` 1.8.1 correspondence across `Json.Tree.Rfc → JSONB bytes → decode → query`. -/
theorem queryJqOnJsonbBytesRfc?_encodeRfcTreeToJsonb (filterSrc : String) {t : Json.Tree.Rfc}
    (hd : (Sqlite.Jsonb.Json.ofJsonTree t).depth ≤ Sqlite.Jsonb.maxDepth)
    (hsz : (Sqlite.Jsonb.Json.ofJsonTree t).encodeList.length < 2 ^ 32)
    (env : Jq.Env Json.Tree.Rfc := Jq.Env.empty) :
    queryJqOnJsonbBytesRfc? filterSrc (encodeRfcTreeToJsonb t) env =
      some (queryJqStr filterSrc t env) :=
  Silmaril.Proofs.Formats.JsonQuery.Jsonb.queryJqOnJsonbBytesRfc?_encodeRfcTreeToJsonb
    filterSrc hd hsz env

end Silmaril.Formats.JsonQuery.Jsonb

module

public import Silmaril.Formats.JsonQuery.SqlitePath.Defs
public import Silmaril.Formats.JsonQuery.Thms
public import Silmaril.Formats.Sqlite.JsonPath.Thms
import Silmaril.Proofs.Formats.JsonQuery.SqlitePath

/-!
# Theorems for `Silmaril.Formats.JsonQuery.SqlitePath`

Public theorem header for SQLite JSON path integration into `Silmaril.Formats.JsonQuery`.
Proofs live in `Silmaril.Proofs.Formats.JsonQuery.SqlitePath`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.SqlitePath

open Silmaril.Formats
open Silmaril.Formats.JsonQuery

/-- Whenever `JsonWire.Path.Reaches` selects `target`, SQLite's `resolveBy` on
`Path.ofJsonPath path` selects the same `target`. -/
theorem queryOnWireAst_of_wirePath_reaches {N : Type}
    {root target : JsonWire.Ast N} {path : JsonPath}
    (h : JsonWire.Path.Reaches root path target) :
    queryOnWireAst root (Sqlite.JsonPath.Path.ofJsonPath path) = some target :=
  Silmaril.Proofs.Formats.JsonQuery.SqlitePath.queryOnWireAst_of_wirePath_reaches h

/-- Four-way correspondence on scalar-Unicode `JsonWire.Ast`: whenever `JsonWire.Path.Reaches`
selects `target`, SQLite `JsonPath`, `JsonWire.Path`, RFC 6901 `JsonPointer`, and `jq`
all select `target`. -/
theorem four_way_of_wirePath_reaches
    {root target : JsonWire.Ast JsonWire.Decimal} {path : JsonPath}
    (hsc : AllKeysScalarUnicode root)
    (hreach : JsonWire.Path.Reaches root path target)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    queryOnWireAst root (Sqlite.JsonPath.Path.ofJsonPath path) = some target ∧
    JsonWire.Path.resolve root path = .ok (some target) ∧
    JsonPointer.resolve root (jsonPathToPointer path) = .ok target ∧
    Jq.eval env (jsonPathToJqExpr path) root = Jq.Outcome.pure target :=
  Silmaril.Proofs.Formats.JsonQuery.SqlitePath.four_way_of_wirePath_reaches hsc hreach env

/-- Whenever a `JsonPathProfile.SQLite` path admits and resolves to `.ok (some target)`,
`Sqlite.JsonPath` resolves `ofProfilePath p` to `some target`. -/
theorem queryOnWireAst_ofProfilePath_of_profile_resolve_some {N : Type}
    {root target : JsonWire.Ast N}
    {p : JsonPathProfile.SQLite.Path} {rpath : JsonPathProfile.ReadPath}
    (hlow : JsonPathProfile.SQLite.lowerRead p = .ok rpath)
    (hres : JsonPathProfile.resolve root rpath = .ok (some target)) :
    queryOnWireAst root (ofProfilePath p) = some target :=
  Silmaril.Proofs.Formats.JsonQuery.SqlitePath.queryOnWireAst_ofProfilePath_of_profile_resolve_some
    hlow hres

/-- Joint SQLite `JsonPath` + `jq` correspondence (including end-relative `[#-d]` / `.[-d]`)
on scalar-Unicode `JsonWire.Ast`. -/
theorem sqlitePath_and_jq_of_profile_resolve_some
    {root target : JsonWire.Ast JsonWire.Decimal}
    {p : JsonPathProfile.SQLite.Path} {rpath : JsonPathProfile.ReadPath}
    (hsc : AllKeysScalarUnicode root)
    (hlow : JsonPathProfile.SQLite.lowerRead p = .ok rpath)
    (hres : JsonPathProfile.resolve root rpath = .ok (some target))
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    queryOnWireAst root (ofProfilePath p) = some target ∧
    Jq.eval env (readPathToJqExpr rpath) root = Jq.Outcome.pure target :=
  Silmaril.Proofs.Formats.JsonQuery.SqlitePath.sqlitePath_and_jq_of_profile_resolve_some
    hsc hlow hres env

/-- Encode/decode/query correspondence for SQLite JSON paths over RFC 8259 bytes. -/
theorem queryOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal)
    (path : Sqlite.JsonPath.Path) :
    queryOnWireBytes (JsonWire.encode a) path = .ok (queryOnWireAst a path) :=
  Silmaril.Proofs.Formats.JsonQuery.SqlitePath.queryOnWireBytes_encode a path

/-- Commutation between `queryOnRfcTree` and `queryOnWireAst` via `wireAstToTree`. -/
theorem queryOnRfcTree_wireAstToTree (a : JsonWire.Ast JsonWire.Decimal)
    (path : Sqlite.JsonPath.Path) :
    queryOnRfcTree (wireAstToTree a) path = (queryOnWireAst a path).map wireAstToTree :=
  Silmaril.Proofs.Formats.JsonQuery.SqlitePath.queryOnRfcTree_wireAstToTree a path

end Silmaril.Formats.JsonQuery.SqlitePath

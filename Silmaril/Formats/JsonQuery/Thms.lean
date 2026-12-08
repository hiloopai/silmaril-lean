module

public import Silmaril.Formats.JsonQuery.Defs
public import Silmaril.Formats.JsonWire.Path.Thms
public import Silmaril.Formats.JsonPathProfile.Thms
public import Silmaril.Formats.JsonPointer.Thms
public import Silmaril.Formats.Jq.Thms
import Silmaril.Proofs.Formats.JsonQuery.Laws

/-!
# Theorems for `Silmaril.Formats.JsonQuery`

Public theorem header for neutral JSON query integration. Proofs live in
`Silmaril.Proofs.Formats.JsonQuery.Laws`.

Covers:
1. **Lossless carrier isomorphism (`JsonWire.Ast` ↔ `Json.Tree.Rfc`)** and RFC 6901
   commutation across `wireAstToTree`.
2. **`AlignedCarrier` & `LawfulJsonCarrier` instances** for `Lean.Json`, `Json.Tree.Rfc`,
   and `JsonWire.Ast JsonWire.Decimal`.
3. **Canonical decimal array-index token round-trip** (`parseArrayToken_natToDecimalToken`).
4. **Cross-query correspondence**:
   * Generic RFC 6901 ↔ `jq` on any `AlignedCarrier` (unique object keys & in-bounds indices).
   * Three-way `JsonWire.Path` ↔ RFC 6901 ↔ `jq` agreement on scalar-Unicode `JsonWire.Ast`.
   * `JsonPathProfile.resolve` (including end-relative `$[#-d]` / `$[-d]`) → `jq` agreement.
5. **Encode/decode/query correspondence on RFC 8259 bytes** via `JsonWire.parse_encode`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery

/-! ## Carrier isomorphism and RFC 6901 commutation -/

theorem treeToWireAst_wireAstToTree (a : JsonWire.Ast JsonWire.Decimal) :
    treeToWireAst (wireAstToTree a) = a :=
  Silmaril.Proofs.Formats.JsonQuery.treeToWireAst_wireAstToTree a

theorem wireAstToTree_treeToWireAst (t : Json.Tree.Rfc) :
    wireAstToTree (treeToWireAst t) = t :=
  Silmaril.Proofs.Formats.JsonQuery.wireAstToTree_treeToWireAst t

theorem resolve_wireAstToTree (a : JsonWire.Ast JsonWire.Decimal)
    (ptr : JsonPointer.JsonPointer) :
    JsonPointer.resolve (wireAstToTree a) ptr =
      (JsonPointer.resolve a ptr).map wireAstToTree :=
  Silmaril.Proofs.Formats.JsonQuery.resolve_wireAstToTree a ptr

/-! ## `AlignedCarrier` and `LawfulJsonCarrier` instances -/

instance instAlignedCarrierLeanJson : AlignedCarrier Lean.Json :=
  Silmaril.Proofs.Formats.JsonQuery.alignedCarrier_leanJson

instance instAlignedCarrierJsonTreeRfc : AlignedCarrier Json.Tree.Rfc :=
  Silmaril.Proofs.Formats.JsonQuery.alignedCarrier_jsonTreeRfc

instance instAlignedCarrierJsonWireAst : AlignedCarrier (JsonWire.Ast JsonWire.Decimal) :=
  Silmaril.Proofs.Formats.JsonQuery.alignedCarrier_jsonWireAst

instance instLawfulJsonCarrierJsonWireAst :
    Jq.LawfulJsonCarrier (JsonWire.Ast JsonWire.Decimal) :=
  Silmaril.Proofs.Formats.JsonQuery.lawfulJsonCarrier_jsonWireAst

/-! ## Array-index token & scalar-Unicode key laws -/

theorem parseArrayToken_natToDecimalToken (n : Nat) :
    JsonPointer.parseArrayToken (natToDecimalToken n) = .ok (.index n) :=
  Silmaril.Proofs.Formats.JsonQuery.parseArrayToken_natToDecimalToken n

theorem unitsToStringLossy_eq_iff_of_scalarUnicode {k : JsonWire.Units} {s : String}
    (hsc : JsonWire.scalarUnicode k = true) :
    (Jq.unitsToStringLossy k == s) = (k == JsonWire.stringUnits s) :=
  Silmaril.Proofs.Formats.JsonQuery.unitsToStringLossy_eq_iff_of_scalarUnicode hsc

/-! ## Cross-query correspondence theorems -/

/-- On any `AlignedCarrier`, a unique object member lookup agrees between RFC 6901 and `jq`. -/
theorem jq_of_pointer_key_unique {V : Type} [JsonPointer.JsonPointerView V] [Jq.JsonCarrier V]
    [AlignedCarrier V] {v child : V} {ms : List (String × V)} {k : String}
    (hview : JsonPointer.JsonPointerView.view v = .object ms)
    (huniq : JsonPointer.lookupMembers ms k = .unique child)
    (step : Nat := 0) (env : Jq.Env V := Jq.Env.empty) :
    JsonPointer.resolveStep step v k = .ok child ∧
    Jq.eval env (.field .identity k false) v = Jq.Outcome.pure child :=
  Silmaril.Proofs.Formats.JsonQuery.jq_of_pointer_key_unique hview huniq step env

/-- On any `AlignedCarrier`, an in-bounds array index lookup agrees between RFC 6901 and `jq`. -/
theorem jq_of_pointer_index_inBounds {V : Type} [JsonPointer.JsonPointerView V] [Jq.JsonCarrier V]
    [AlignedCarrier V] {v : V} {xs : Array V} {i : Nat}
    (hview : JsonPointer.JsonPointerView.view v = .array xs)
    (hlt : i < xs.size)
    (hnum : Jq.JsonCarrier.view (Jq.JsonCarrier.mkNumber (V := V) (.ofNat i)) =
      .number (.ofNat i))
    (step : Nat := 0) (env : Jq.Env V := Jq.Env.empty) :
    JsonPointer.resolveStep step v (natToDecimalToken i) = .ok xs[i] ∧
    Jq.eval env (.index .identity (.lit (.number (.ofNat i))) false) v =
      Jq.Outcome.pure xs[i] :=
  Silmaril.Proofs.Formats.JsonQuery.jq_of_pointer_index_inBounds hview hlt hnum step env

/-- Three-way agreement on scalar-Unicode `JsonWire.Ast`: whenever `JsonWire.Path.Reaches`
selects `target`, `JsonWire.Path.resolve`, RFC 6901 `JsonPointer.resolve`, and `Jq.eval`
all select the exact same `target`. -/
theorem three_way_of_wirePath_reaches
    {root target : JsonWire.Ast JsonWire.Decimal} {path : JsonPath}
    (hsc : AllKeysScalarUnicode root)
    (hreach : JsonWire.Path.Reaches root path target)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    JsonWire.Path.resolve root path = .ok (some target) ∧
    JsonPointer.resolve root (jsonPathToPointer path) = .ok target ∧
    Jq.eval env (jsonPathToJqExpr path) root = Jq.Outcome.pure target :=
  Silmaril.Proofs.Formats.JsonQuery.three_way_of_wirePath_reaches hsc hreach env

/-- Agreement between `JsonPathProfile.resolve` (including end-relative `$[#-d]` / `$[-d]`)
and `Jq.eval` on scalar-Unicode `JsonWire.Ast`: whenever a singular read path resolves to
`.ok (some target)`, `Jq.eval` on `readPathToJqExpr` yields `Jq.Outcome.pure target`. -/
theorem jq_eval_of_readPath_resolve_some
    {root target : JsonWire.Ast JsonWire.Decimal} {rpath : JsonPathProfile.ReadPath}
    (hsc : AllKeysScalarUnicode root)
    (hres : JsonPathProfile.resolve root rpath = .ok (some target))
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    Jq.eval env (readPathToJqExpr rpath) root = Jq.Outcome.pure target :=
  Silmaril.Proofs.Formats.JsonQuery.jq_eval_of_readPath_resolve_some hsc hres env

/-- Agreement between `JsonWire.Path.Reaches` and typed `Jq.getPath` (`jsonPathToJqPath`)
on scalar-Unicode `JsonWire.Ast`. -/
theorem jq_getPath_of_wirePath_reaches
    {root target : JsonWire.Ast JsonWire.Decimal} {path : JsonPath}
    (hsc : AllKeysScalarUnicode root)
    (hreach : JsonWire.Path.Reaches root path target) :
    Jq.getPath root (jsonPathToJqPath path) = Jq.Outcome.pure target :=
  Silmaril.Proofs.Formats.JsonQuery.jq_getPath_of_wirePath_reaches hsc hreach

/-- Agreement between `JsonPathProfile.resolve` (including end-relative `$[#-d]` / `$[-d]`)
and typed `Jq.getPath` (`readPathToJqPath`) on scalar-Unicode `JsonWire.Ast`. -/
theorem jq_getPath_of_readPath_resolve_some
    {root target : JsonWire.Ast JsonWire.Decimal} {rpath : JsonPathProfile.ReadPath}
    (hsc : AllKeysScalarUnicode root)
    (hres : JsonPathProfile.resolve root rpath = .ok (some target)) :
    Jq.getPath root (readPathToJqPath rpath) = Jq.Outcome.pure target :=
  Silmaril.Proofs.Formats.JsonQuery.jq_getPath_of_readPath_resolve_some hsc hres

/-! ## Encode / decode / query correspondence on RFC 8259 bytes -/

theorem parseWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal) :
    parseWireBytes (JsonWire.encode a) = .ok a :=
  Silmaril.Proofs.Formats.JsonQuery.parseWireBytes_encode a

theorem queryPointerOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal)
    (ptr : JsonPointer.JsonPointer) :
    queryPointerOnWireBytes (JsonWire.encode a) ptr =
      (queryPointer a ptr).mapError PointerEvalError.resolve :=
  Silmaril.Proofs.Formats.JsonQuery.queryPointerOnWireBytes_encode a ptr

theorem queryPointerStrOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal) (ptrStr : String) :
    queryPointerStrOnWireBytes (JsonWire.encode a) ptrStr = queryPointerStr a ptrStr :=
  Silmaril.Proofs.Formats.JsonQuery.queryPointerStrOnWireBytes_encode a ptrStr

theorem queryJqOnWireBytes_encode (filterSrc : String) (a : JsonWire.Ast JsonWire.Decimal)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal) := Jq.Env.empty) :
    queryJqOnWireBytes filterSrc (JsonWire.encode a) env =
      (queryJqStr filterSrc a env).mapError JqStageError.query :=
  Silmaril.Proofs.Formats.JsonQuery.queryJqOnWireBytes_encode filterSrc a env

theorem queryRfc9535SingularOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal)
    (q : JsonPathProfile.Rfc9535.Query) :
    queryRfc9535SingularOnWireBytes (JsonWire.encode a) q =
      match JsonPathProfile.Rfc9535.lower q with
      | .error e => .error (.rfc9535Admission e)
      | .ok path => (JsonPathProfile.resolve a path).mapError SingularPathError.lookup :=
  Silmaril.Proofs.Formats.JsonQuery.queryRfc9535SingularOnWireBytes_encode a q

theorem querySqliteSingularOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal)
    (p : JsonPathProfile.SQLite.Path) :
    querySqliteSingularOnWireBytes (JsonWire.encode a) p =
      match JsonPathProfile.SQLite.lowerRead p with
      | .error e => .error (.sqliteAdmission e)
      | .ok path => (JsonPathProfile.resolve a path).mapError SingularPathError.lookup :=
  Silmaril.Proofs.Formats.JsonQuery.querySqliteSingularOnWireBytes_encode a p

end Silmaril.Formats.JsonQuery

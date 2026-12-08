module

public import Silmaril.Formats.Sqlite.JsonPath.Profile.Defs
public import Silmaril.Formats.Json.Ordered

import Silmaril.Proofs.Formats.Sqlite.JsonPath.Profile

public section

namespace Silmaril.Formats.Sqlite.JsonPath.Profile

open Silmaril.Formats Silmaril.Formats.Sqlite.JsonPath

/-! ## AST isomorphism with `JsonPathProfile.SQLite` -/

@[simp] theorem ofProfileStep_toProfileStep (s : Step) :
    ofProfileStep (toProfileStep s) = s :=
  Proofs.Formats.Sqlite.JsonPath.Profile.ofProfileStep_toProfileStep s

@[simp] theorem toProfileStep_ofProfileStep (s : JsonPathProfile.SQLite.Step) :
    toProfileStep (ofProfileStep s) = s :=
  Proofs.Formats.Sqlite.JsonPath.Profile.toProfileStep_ofProfileStep s

@[simp] theorem ofProfilePath_toProfilePath (p : Path) :
    ofProfilePath (toProfilePath p) = p :=
  Proofs.Formats.Sqlite.JsonPath.Profile.ofProfilePath_toProfilePath p

@[simp] theorem toProfilePath_ofProfilePath (p : JsonPathProfile.SQLite.Path) :
    toProfilePath (ofProfilePath p) = p :=
  Proofs.Formats.Sqlite.JsonPath.Profile.toProfilePath_ofProfilePath p

theorem toProfilePath_ofReadPath (rpath : JsonPathProfile.ReadPath) :
    toProfilePath (ofReadPath rpath) = JsonPathProfile.SQLite.ofReadPath rpath :=
  Proofs.Formats.Sqlite.JsonPath.Profile.toProfilePath_ofReadPath rpath

/-! ## Truthful common-fragment theorem -/

/-- On any duplicate-free (`WellFormed`) `JsonWire.Ast N`, `JsonPathProfile.resolve`
agrees with SQLite's first-match `resolveWire` on every `ReadPath`. -/
theorem resolve_eq_ok_resolveWire_of_wellFormed {N : Type}
    {root : JsonWire.Ast N} (hwf : root.WellFormed) (rpath : JsonPathProfile.ReadPath) :
    JsonPathProfile.resolve root rpath = .ok (resolveWire root (ofReadPath rpath)) :=
  Proofs.Formats.Sqlite.JsonPath.Profile.resolve_eq_ok_resolveWire_of_wellFormed hwf rpath

/-- **Common-fragment agreement theorem**: on any duplicate-free (`WellFormed`)
`JsonWire.Ast N` and any shared singular read path (`rpath.IsShared`: no NUL in
member names, indices and positive end-distances within RFC 9535's I-JSON bound
`2^53 - 1`, no `[#]` or `[#-0]`), all three agree:
1. `JsonPathProfile.Rfc9535.lower` + `JsonPathProfile.resolve`,
2. `JsonPathProfile.SQLite.lowerRead` + `JsonPathProfile.resolve`, and
3. `Sqlite.JsonPath.Profile.resolveWire` (first-match SQLite evaluation). -/
theorem common_fragment_resolve_of_wellFormed {N : Type}
    {root : JsonWire.Ast N} (hwf : root.WellFormed)
    {rpath : JsonPathProfile.ReadPath} (hshared : rpath.IsShared) :
    (JsonPathProfile.Rfc9535.lower (JsonPathProfile.Rfc9535.ofReadPath rpath)).map
        (JsonPathProfile.resolve root) = .ok (.ok (resolveWire root (ofReadPath rpath))) ∧
    (JsonPathProfile.SQLite.lowerRead (toProfilePath (ofReadPath rpath))).map
        (JsonPathProfile.resolve root) = .ok (.ok (resolveWire root (ofReadPath rpath))) := by
  rw [toProfilePath_ofReadPath,
    (JsonPathProfile.shared_resolve root hshared).1,
    (JsonPathProfile.shared_resolve root hshared).2,
    resolve_eq_ok_resolveWire_of_wellFormed hwf rpath]
  exact ⟨rfl, rfl⟩

/-! ## Documented non-equivalences and unsupported constructs

Outside the common fragment above, the models intentionally diverge:
- **Duplicate object keys**: SQLite selects the first matching member;
  `JsonPathProfile.resolve` reports `.error (.duplicateKey _)`.
- **`[#]` and `[#-0]` on reads**: SQLite returns `none` (SQL `NULL`);
  `JsonPathProfile.SQLite.lowerRead` rejects both at admission.
- **Indices above `2^53 - 1`**: SQLite accepts them; `JsonPathProfile.Rfc9535.lower`
  rejects them with `.error (.indexOutOfRange _)`.
- **Unsupported RFC 9535 constructs in SQLite**: wildcards (`[*]`), slices, filters,
  descendant segments (`..`), multi-selector children, and negative bracket syntax
  (`[-1]`, which SQLite spells `[#-1]`).
- **Unsupported SQLite constructs in `JsonPathProfile`**: `[#]`, `[#-0]`, path
  mutations (`json_insert`, `json_replace`, `json_set`, `json_remove`,
  `json_array_insert`), and SQLite's lazy/interleaved tail parsing.
-/

/-- Non-equivalence witness: duplicate object keys (first-match vs duplicate error). -/
theorem nonEquiv_duplicateKey_wire :
    let doc : JsonWire.Ast JsonWire.Decimal :=
      KeyedRawJson.mapOf [
        (JsonWire.stringUnits "a", .scalar (some (.bool true))),
        (JsonWire.stringUnits "a", .scalar (some (.bool false)))
      ]
    resolveWire doc [.bareLabel "a"] = some (.scalar (some (.bool true))) ∧
    JsonPathProfile.resolve doc [.absolute (.key "a")] = .error (.duplicateKey "a") := by
  constructor <;>
    simp [resolveWire, resolveBy, resolveStepBy, JsonPathProfile.resolve,
      JsonPathProfile.resolveStep, JsonWire.Path.resolveStep, RawJsonPath.resolveStepBy,
      KeyedRawJson.mapOf]

/-- Non-equivalence witness: `[#]` yields `none` on read in SQLite, whereas
`JsonPathProfile.SQLite.lowerRead` rejects it at admission. -/
theorem nonEquiv_append_admission :
    resolveWire (KeyedRawJson.listOf ([] : List (JsonWire.Ast JsonWire.Decimal))) [.append] =
      none ∧
    JsonPathProfile.SQLite.lowerRead (toProfilePath [.append]) = .error .appendPosition := by
  exact ⟨rfl, rfl⟩

/-- Non-equivalence witness: `[#-0]` yields `none` on read in SQLite, whereas
`JsonPathProfile.SQLite.lowerRead` rejects it at admission. -/
theorem nonEquiv_fromEnd_zero_admission :
    resolveWire (KeyedRawJson.listOf ([] : List (JsonWire.Ast JsonWire.Decimal))) [.fromEnd 0] =
      none ∧
    JsonPathProfile.SQLite.lowerRead (toProfilePath [.fromEnd 0]) = .error .zeroFromEnd := by
  exact ⟨rfl, rfl⟩

/-- Non-equivalence witness: index `2^53` exceeds RFC 9535's I-JSON bound in
`JsonPathProfile.Rfc9535.lower`, while SQLite admits it (yielding `none` on `[]`). -/
theorem nonEquiv_large_index_rfc :
    JsonPathProfile.Rfc9535.lower [.child [.index 9007199254740992]] =
      .error (.indexOutOfRange 9007199254740992) ∧
    resolveWire (KeyedRawJson.listOf ([] : List (JsonWire.Ast JsonWire.Decimal)))
      [.index 9007199254740992] = none := by
  constructor
  · cbv
  · simp [resolveWire, resolveBy, resolveStepBy, KeyedRawJson.listOf]

end Silmaril.Formats.Sqlite.JsonPath.Profile

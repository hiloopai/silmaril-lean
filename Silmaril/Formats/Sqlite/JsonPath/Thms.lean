module

public import Silmaril.Formats.Sqlite.JsonPath.Defs
public import Silmaril.Formats.Json.RawPath.Thms
public import Silmaril.Formats.Json.Ordered

import Silmaril.Proofs.Formats.Sqlite.JsonPath.Basic

public section

namespace Silmaril.Formats.Sqlite.JsonPath

universe u v

section Resolve

variable {Key : Type v} {Scalar : Type u} [BEq Key]

/-- The empty path `$` resolves to the root itself. -/
@[simp] theorem resolveBy_nil (encodeKey : String → Key) (root : KeyedRawJson Key Scalar) :
    resolveBy encodeKey root [] = some root := rfl

/-- The empty path `$` resolves to the root itself. -/
@[simp] theorem resolve_nil (root : RawJson Scalar) : resolve root [] = some root := rfl

/-- `[#]` finds no element on a read. -/
@[simp] theorem resolveStepBy_append (encodeKey : String → Key) (root : KeyedRawJson Key Scalar) :
    resolveStepBy encodeKey root .append = none := rfl

/-- `[#-0]` finds no element on a read, matching `[#]`. -/
@[simp] theorem resolveStepBy_fromEnd_zero (encodeKey : String → Key)
    (root : KeyedRawJson Key Scalar) :
    resolveStepBy encodeKey root (.fromEnd 0) = none := rfl

/-- On reads, `[#-0]` and `[#]` are indistinguishable. -/
theorem resolveStepBy_fromEnd_zero_eq_append (encodeKey : String → Key)
    (root : KeyedRawJson Key Scalar) :
    resolveStepBy encodeKey root (.fromEnd 0) = resolveStepBy encodeKey root .append := rfl

/-- An end-relative step `[#-(n+1)]` selects exactly the element whose index plus
`n + 1` equals the array length. -/
theorem resolveStepBy_fromEnd_eq_some_iff (encodeKey : String → Key)
    (items : RawSyn Key Scalar .arr) (n : Nat) (target : KeyedRawJson Key Scalar) :
    resolveStepBy encodeKey (.list items) (.fromEnd (n + 1)) = some target ↔
      ∃ i : Nat, i + (n + 1) = items.toList.length ∧ items.toList[i]? = some target :=
  Proofs.Formats.Sqlite.JsonPath.resolveStepBy_fromEnd_eq_some_iff encodeKey items n target

/-- On ordinary key/index paths, `resolveBy` agrees with `RawSyn.get?` (first-match). -/
theorem resolveBy_ofJsonPath_eq_get? (encodeKey : String → Key)
    (root : KeyedRawJson Key Scalar) (path : JsonPath) :
    resolveBy encodeKey root (Path.ofJsonPath path) =
      root.get? (path.map (RawJsonPath.mapStep encodeKey)) :=
  Proofs.Formats.Sqlite.JsonPath.resolveBy_ofJsonPath_eq_get? encodeKey root path

/-- On ordinary key/index paths over `RawJson`, `resolve` agrees with `RawSyn.get?`. -/
theorem resolve_ofJsonPath_eq_get? (root : RawJson Scalar) (path : JsonPath) :
    resolve root (Path.ofJsonPath path) = root.get? path :=
  Proofs.Formats.Sqlite.JsonPath.resolve_ofJsonPath_eq_get? root path

/-- When every object in `root` has duplicate-free keys (`WellFormed`), SQLite's
first-match resolution agrees with `RawJsonPath.resolve` on ordinary paths. -/
theorem resolve_ofJsonPath_eq_rawJsonPath_of_wellFormed
    {root : RawJson Scalar} (h : root.WellFormed) (path : JsonPath) :
    RawJsonPath.resolve root path = .ok (resolve root (Path.ofJsonPath path)) :=
  Proofs.Formats.Sqlite.JsonPath.resolve_ofJsonPath_eq_rawJsonPath_of_wellFormed h path

/-- Witness of non-equivalence on duplicate keys: SQLite selects the first matching
member whereas `RawJsonPath.resolve` reports `.error (.duplicateKey "a")`. -/
theorem duplicateKey_firstMatch_ne_rawJsonPath :
    let doc : RawJson Nat := RawJson.mapOf [("a", .scalar 1), ("a", .scalar 2)]
    resolve doc [.bareLabel "a"] = some (.scalar 1) ∧
    RawJsonPath.resolve doc [.key "a"] = .error (.duplicateKey "a") := by
  constructor <;>
    simp [resolve, resolveBy, resolveStepBy, RawJsonPath.resolve, RawJsonPath.resolveBy,
      RawJsonPath.resolveStepBy, RawJson.mapOf, KeyedRawJson.mapOf]

end Resolve

section Update

variable {Key : Type v} {Scalar : Type u} [BEq Key]

@[simp] theorem jsonInsert_nil (root val : RawJson Scalar) :
    jsonInsert root [] val = root := rfl

@[simp] theorem jsonReplace_nil (root val : RawJson Scalar) :
    jsonReplace root [] val = val := rfl

@[simp] theorem jsonSet_nil (root val : RawJson Scalar) :
    jsonSet root [] val = val := rfl

@[simp] theorem jsonRemove_nil (root : RawJson Scalar) :
    jsonRemove root [] = none := rfl

@[simp] theorem jsonArrayInsert_nil (root val : RawJson Scalar) :
    jsonArrayInsert root [] val = .ok root := rfl

/-- `json_insert` is a no-op when the target path already exists. -/
theorem jsonInsert_eq_self_of_resolve_some {root : RawJson Scalar} {path : Path}
    {target : RawJson Scalar} (h : resolve root path = some target) (val : RawJson Scalar) :
    jsonInsert root path val = root :=
  Proofs.Formats.Sqlite.JsonPath.jsonInsert_eq_self_of_resolve_some h val

/-- `json_replace` is a no-op when the target path is missing. -/
theorem jsonReplace_eq_self_of_resolve_none {root : RawJson Scalar} {path : Path}
    (h : resolve root path = none) (val : RawJson Scalar) :
    jsonReplace root path val = root :=
  Proofs.Formats.Sqlite.JsonPath.jsonReplace_eq_self_of_resolve_none h val

/-- `json_remove` is a no-op when the target path is missing. -/
theorem jsonRemove_eq_some_self_of_resolve_none {root : RawJson Scalar} {path : Path}
    (h : resolve root path = none) :
    jsonRemove root path = some root :=
  Proofs.Formats.Sqlite.JsonPath.jsonRemove_eq_some_self_of_resolve_none h

/-- `json_set` agrees with `json_replace` whenever the target path exists. -/
theorem jsonSet_eq_jsonReplace_of_resolve_some {root : RawJson Scalar} {path : Path}
    {target : RawJson Scalar} (h : resolve root path = some target) (val : RawJson Scalar) :
    jsonSet root path val = jsonReplace root path val :=
  Proofs.Formats.Sqlite.JsonPath.jsonSet_eq_jsonReplace_of_resolve_some h val

/-- `json_set` agrees with `json_insert` whenever the target path is missing. -/
theorem jsonSet_eq_jsonInsert_of_resolve_none {root : RawJson Scalar} {path : Path}
    (h : resolve root path = none) (val : RawJson Scalar) :
    jsonSet root path val = jsonInsert root path val :=
  Proofs.Formats.Sqlite.JsonPath.jsonSet_eq_jsonInsert_of_resolve_none h val

/-- Observed SQLite 3.54.1 quirk: `[#-0]` behaves identically to `[#]` on all
update modes (appending on `insert`, `set`, and `arrayInsert`; no-op on
`replace` and `remove`). -/
theorem updateBy_fromEnd_zero_eq_append (encodeKey : String → Key) (mode : EditMode)
    (root : KeyedRawJson Key Scalar) (rest : Path) (val : Option (KeyedRawJson Key Scalar)) :
    updateBy encodeKey mode root (.fromEnd 0 :: rest) val =
      updateBy encodeKey mode root (.append :: rest) val :=
  Proofs.Formats.Sqlite.JsonPath.updateBy_fromEnd_zero_eq_append encodeKey mode root rest val

end Update

end Silmaril.Formats.Sqlite.JsonPath

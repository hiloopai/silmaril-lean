module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl

public section

/-! # The type section, with no Boolean subtyping: the checker decides it

* `groupsOkC_iff_decl`: in an environment where every type descends (`Descends`, from
  `SubtypeDecl`), `TypeSectionCore`'s `GroupsOkC` is equivalent to `GroupsOkD` here; value
  matching by `SubtypeDecl.valSub_iff`, defined-type matching by
  `SubtypeDecl.defSub_iff_of_descends`.
* `superLt_of_typeSectionOkD`: `TypeSectionOkD gs` alone makes every declared supertype in
  `TypeEnv.ofGroups gs` come earlier (from its `superBefore` fields), so every type descends
  (`SubtypeDecl.descends_of_superLt`).
* `typeSectionOkC_iff_decl`: `TypeSectionOkC gs ↔ TypeSectionOkD gs` for every type section,
  with no premise (both sides are equivalent to `checkTypes gs = .ok ()`).
* `checkTypes_ok_iff_decl`: `checkTypes gs = .ok () ↔ TypeSectionOkD gs`, for every type
  section, with no premise and no fuel. The forward direction gets `Descends` from
  `descends_of_checkTypes`, the backward one from `superLt_of_typeSectionOkD`.

`E.eqv` inside `DefSubD` is still the production canonical-class test, as the checker writes
it; there is no independent specification of recursive type equivalence here. These are
statements about type-section acceptance (`checkTypes`) only, not about full module
validation. Only public headers of `TypeSectionCore` and `SubtypeDecl` are used. No existing
judgement or statement changes; `SubtypeDecl.Thms` gains one restatement
(`descends_of_superLt`) of a proof already in its proof module. Proofs in
`Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- With every type descending, `TypeSectionCore`'s groups judgement is the one here. -/
theorem groupsOkC_iff_decl {E : TypeEnv} (hd : ∀ x, Descends E x) (base : Nat)
    (gs : List BRecType) : GroupsOkC E base gs ↔ GroupsOkD E base gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.groupsOkC_iff_D hd base gs

/-- A declaratively valid type section declares every supertype before its subtype. -/
theorem superLt_of_typeSectionOkD {gs : List BRecType} (h : TypeSectionOkD gs) :
    ∀ x s, (TypeEnv.ofGroups gs).sup? x = some s → s < x :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.superLt_of_typeSectionOkD h

/-- `TypeSectionOkC` and `TypeSectionOkD` agree on every type section. -/
theorem typeSectionOkC_iff_decl (gs : List BRecType) : TypeSectionOkC gs ↔ TypeSectionOkD gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.typeSectionOkC_iff_D gs

/-- **The type-section verdict, with no Boolean subtyping.** -/
theorem checkTypes_ok_iff_decl (gs : List BRecType) :
    checkTypes gs = .ok () ↔ TypeSectionOkD gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.checkTypes_ok_iff_decl gs

end Silmaril.Wasm.Wax.Full.Validate

module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

public section

/-! # The verdict does not depend on binder names

Parameter, field and type names in the type section are erased wherever the validator
reads it (`eraseRec`, in `TypeEnv.ofGroups` and `checkTypes`). The proposals a module uses
do not depend on names either. Together these give `checkModule_eraseTypes`: erasing
every binder name of a module's types leaves `checkModule`'s verdict unchanged.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem eraseSub_idem (s : BSubType) : eraseSub (eraseSub s) = eraseSub s := by
  rcases s with ⟨typ, sup, fin, d, b⟩
  cases typ <;> simp [eraseSub, Array.map_map, Function.comp_def]

theorem eraseRec_idem (t : BRecType) : eraseRec (eraseRec t) = eraseRec t := by
  simp [eraseRec, Array.map_map, Function.comp_def, eraseSub_idem]

theorem map_eraseRec_idem (gs : List BRecType) :
    (gs.map eraseRec).map eraseRec = gs.map eraseRec := by
  simp [List.map_map, Function.comp_def, eraseRec_idem]

theorem ofGroups_eraseRec (gs : List BRecType) :
    TypeEnv.ofGroups (gs.map eraseRec) = TypeEnv.ofGroups gs := by
  simp only [TypeEnv.ofGroups, map_eraseRec_idem]

theorem checkTypes_eraseRec (gs : List BRecType) :
    checkTypes (gs.map eraseRec) = checkTypes gs := by
  simp only [checkTypes, map_eraseRec_idem, ofGroups_eraseRec]

theorem proposals_eraseSub (s : BSubType) : (eraseSub s).proposals = s.proposals := by
  rcases s with ⟨typ, sup, fin, d, b⟩
  cases typ <;> simp [eraseSub, SubType.proposals, CompType.proposals, List.flatMap_map]

theorem proposals_eraseRec (g : BRecType) :
    (eraseRec g).toList.flatMap (·.2.proposals) = g.toList.flatMap (·.2.proposals) := by
  simp [eraseRec, List.flatMap_map, proposals_eraseSub]

theorem proposals_eraseTypes (m : Module) : (eraseTypes m).proposals = m.proposals := by
  simp only [eraseTypes, Module.proposals, List.flatMap_map, proposals_eraseRec]

theorem moduleCtx_eraseTypes (m : Module) (cd : Bool) :
    moduleCtx (eraseTypes m) cd = moduleCtx m cd := by
  simp only [moduleCtx, eraseTypes, ofGroups_eraseRec]
  rfl

theorem checkDecls_eraseTypes (m : Module) (C : Ctx) :
    checkDecls (eraseTypes m) C = checkDecls m C := by
  unfold checkDecls eraseTypes; rfl

theorem checkCode_eraseTypes (m : Module) (C : Ctx) (c : Code) (k : Nat) :
    checkCode (eraseTypes m) C c k = checkCode m C c k := by
  unfold checkCode eraseTypes; rfl

theorem checkCodes_eraseTypes (m : Module) (C : Ctx) :
    ∀ cs, checkCodes (eraseTypes m) C cs = checkCodes m C cs
  | [] => rfl
  | (c, k) :: cs => by simp only [checkCodes, checkCode_eraseTypes, checkCodes_eraseTypes m C cs]

/-- **The verdict does not depend on binder names.** -/
theorem checkModule_eraseTypes (m : Module) (cd : Bool) :
    checkModule (eraseTypes m) cd = checkModule m cd := by
  have hc : checkCovered (eraseTypes m) cd = checkCovered m cd := by
    simp only [checkCovered, moduleCtx_eraseTypes]
    rw [show (eraseTypes m).types = m.types.map eraseRec from rfl, checkTypes_eraseRec,
      checkDecls_eraseTypes, checkCodes_eraseTypes]
    rfl
  simp only [checkModule, proposals_eraseTypes, hc]
  rfl

end Silmaril.Wasm.Wax.Full.Validate

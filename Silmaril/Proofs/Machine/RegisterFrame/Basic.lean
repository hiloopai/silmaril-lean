module

public import Silmaril.Machine.RegisterFrame.Defs

/-!
# Proofs: register-file frames

The pointwise behaviour of `RegisterFrame.subset` and its agreement with
`RegisterFile.write`; restated in `Silmaril/Machine/RegisterFrame/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.RegisterFrame

open Silmaril.Machine
open Silmaril.Machine.RegisterFrame

universe u v

theorem subset_put_of_mem {Reg : Type u} (V : Reg → Type v) (P : Reg → Prop) [DecidablePred P]
    (regs : ∀ r, V r) (x : ∀ r : {r // P r}, V r) {r : Reg} (h : P r) :
    (subset V P).put regs x r = x ⟨r, h⟩ := by
  simp [subset, ofEquiv, Equiv.piEquivPiSubtypeProd, h]

theorem subset_put_of_not_mem {Reg : Type u} (V : Reg → Type v) (P : Reg → Prop)
    [DecidablePred P] (regs : ∀ r, V r) (x : ∀ r : {r // P r}, V r) {r : Reg} (h : ¬ P r) :
    (subset V P).put regs x r = regs r := by
  simp [subset, ofEquiv, Equiv.piEquivPiSubtypeProd, h]

theorem fileSubset_lift_write {Register : Type u} {Value : Type v} [DecidableEq Register]
    (P : Register → Prop) [DecidablePred P] (dest : {r // P r}) (value : Value)
    (regs : RegisterFile Register Value) :
    (fileSubset Value P).lift (fun x => RegisterFile.write x dest value) regs =
      RegisterFile.write regs dest.1 value := by
  funext r
  by_cases h : P r
  · rw [lift, fileSubset, subset_put_of_mem _ P _ _ h]
    by_cases hr : r = dest.1
    · subst hr
      simp [RegisterFile.write]
    · have hne : (⟨r, h⟩ : {r // P r}) ≠ dest := fun e => hr (congrArg Subtype.val e)
      simp [RegisterFile.write, hr, hne, subset, ofEquiv, Equiv.piEquivPiSubtypeProd]
  · rw [lift, fileSubset, subset_put_of_not_mem _ P _ _ h]
    have hr : r ≠ dest.1 := fun e => h (e ▸ dest.2)
    simp [RegisterFile.write, hr]

end Silmaril.Proofs.Machine.RegisterFrame

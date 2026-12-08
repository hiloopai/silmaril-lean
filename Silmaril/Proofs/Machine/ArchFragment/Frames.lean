module

public import Silmaril.Machine.ArchFragment.Frames.Defs

/-!
# Proofs: widening of register-file frames

Restated in `Silmaril/Machine/ArchFragment/Frames/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.ArchFragment

open Silmaril.Machine
open Silmaril.Machine.RegisterFrame

universe u v

theorem subset_put_apply {Reg : Type u} (V : Reg → Type v) (P : Reg → Prop) [DecidablePred P]
    (regs : ∀ r, V r) (x : ∀ r : {r // P r}, V r) (r : Reg) :
    (subset V P).put regs x r = if h : P r then x ⟨r, h⟩ else regs r := by
  by_cases h : P r
  · simp only [h, dite_true]; exact subset_put_of_mem V P regs x h
  · simp only [h, dite_false]; exact subset_put_of_not_mem V P regs x h

theorem subset_comp_widen {Reg : Type u} (V : Reg → Type v) (P Q : Reg → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ r, P r → Q r) :
    (subset V Q).comp (widen V h) = subset V P := by
  ext regs x r
  · rfl
  · simp only [comp_put, subset_put_apply, widen]
    by_cases hp : P r
    · simp [hp, h r hp]
    · by_cases hq : Q r <;> simp [hp, hq]

theorem widen_refl {Reg : Type u} (V : Reg → Type v) (P : Reg → Prop) [DecidablePred P] :
    widen V (P := P) (fun _ h => h) = RegisterFrame.id _ := by
  ext x y r
  · rfl
  · simp [widen, r.2, RegisterFrame.id]

theorem widen_comp_widen {Reg : Type u} (V : Reg → Type v) {P Q R : Reg → Prop}
    [DecidablePred P] [DecidablePred Q] (hpq : ∀ r, P r → Q r) (hqr : ∀ r, Q r → R r) :
    (widen V hqr).comp (widen V hpq) = widen V fun r h => hqr r (hpq r h) := by
  ext x y r
  · rfl
  · simp only [comp_put, widen]
    by_cases hp : P r.1
    · simp [hp, hpq r.1 hp]
    · by_cases hq : Q r.1 <;> simp [hp, hq]

end Silmaril.Proofs.Machine.ArchFragment

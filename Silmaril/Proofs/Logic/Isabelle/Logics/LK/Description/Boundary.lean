module

public import Silmaril.Logic.Isabelle.Logics.LK.Description.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK.Description

open Silmaril.Logic.Isabelle.Logics
open LK.Description
open LK0 (DescriptionModel)

private theorem values (M : DescriptionModel) : LK0.FirstOrder.valid M equation ↔
    M.select (fun _ => False) = M.select (fun _ => True) := by
  have he : (fun _ : M.base.carrier => False → False) = fun _ => True := by simp
  rw [← he]
  constructor
  · intro h
    obtain ⟨_, hp, hv⟩ := h Fin.elim0 (fun _ h => nomatch h) (fun _ h => nomatch h)
    rw [List.mem_singleton.mp hp] at hv
    exact hv
  · exact fun hv _ _ _ => ⟨_, .head _, hv⟩

theorem fixed_valid (M : LK0.Model) : LK.sat M equation := by
  let N := DescriptionModel.fixed M
  apply (values N).mpr
  by_cases h : ∃! _ : N.base.carrier, True
  · exact h.unique trivial trivial
  · rw [LK0.Expr.select_nonunique N (fun _ => False) (by rintro ⟨_, hf, _⟩; exact hf),
      LK0.Expr.select_nonunique N (fun _ => True) h]
    rfl

theorem varied_refutes : ¬ LK0.FirstOrder.valid varied equation := by
  rw [values]
  have h : ¬ ∃! _ : varied.base.carrier, True :=
    fun h => Bool.false_ne_true (h.unique trivial trivial)
  rw [LK0.Expr.select_nonunique varied (fun _ => False) (by rintro ⟨_, hf, _⟩; exact hf),
    LK0.Expr.select_nonunique varied (fun _ => True) h]
  simp [varied]

end Silmaril.Proofs.Logic.Isabelle.Logics.LK.Description

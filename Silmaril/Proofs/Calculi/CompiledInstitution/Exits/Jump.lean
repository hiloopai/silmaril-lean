module

public import Silmaril.Calculi.CompiledInstitution.Exits.Defs

public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Proofs
open _root_.SSA (Sig Rgn)
open Calculi.SSABridge Relational

variable {S : Sig}

theorem jump_iff (M : Model S) (older : Bool) (d : M.interp.ctx []) (l : Nat)
    (v : Isotope.Value (Atom M.interp)) :
    returns M [] (recordRegion (Rgn.br (if older then .s .z else .z) .unit :
      Rgn S [] [.unit, .unit]).tr) d l v ↔ l = older.toNat ∧ v = .unit := by
  unfold returns
  rw [recordRegion_eval_iff (P := .reg) (Γ := []) _ (bound := environment M.interp [] d) (fun i => Fin.elim0 i)]
  cases older <;> simp [labelCode, Rgn.tr, SSA.LTm.proj, SSA.LTm.D, SSA.Tm.subst₁, SSA.Tm.substTop,
      SSA.Tm.subst, SSA.Tm.up, SSA.Subst.cons, toIter]
  all_goals constructor
  case false.mpr => rintro ⟨rfl, rfl⟩; exact ⟨by decide, .inr .unit⟩
  case true.mpr => rintro ⟨rfl, rfl⟩; exact ⟨by decide, .inl (.inr .unit)⟩
  all_goals
    rintro ⟨hl, he⟩
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> simp only [recordTag] at he <;> cases he
    rename_i he
    cases he
    first | exact ⟨rfl, rfl⟩ | rename_i hu; cases hu; exact ⟨rfl, rfl⟩

end Silmaril.SSA.CompiledInstitution.Exits.Proofs

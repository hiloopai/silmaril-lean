module

public import Silmaril.Logic.Smt.NelsonOppen.Properties.Syntax.Defs

public section

namespace Silmaril.Logic.Smt.NelsonOppen.Properties.Proofs

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Smt.NelsonOppen
open Silmaril.Logic.Smt.NelsonOppen.Properties

variable {L : FOL.Signature} {n m : Nat} {Γ : Fin n → L.S} {Δ : Fin m → L.S}

theorem restrict_appendAssignment {S : Type} {Γ : Fin n → S} {Θ : Fin m → S}
    {A : S → Type} (ρ : ∀ i, A (Γ i)) (τ : ∀ i, A (Θ i)) :
    restrict (oldVars Γ Θ) (appendAssignment ρ τ) = ρ := by
  funext i
  change (oldVars Γ Θ i).property ▸ appendAssignment ρ τ (i.castAdd m) = ρ i
  simp only [appendAssignment, oldVars, freshVars, Fin.addCases_left]
  have cancel {a b : S} (h : a = b) (x : A b) : (h ▸ (h.symm ▸ x : A a)) = x := by
    cases h
    rfl
  exact cancel (Fin.addCases_left i) (ρ i)

theorem renameFormula_quantifierFree (f : ContextMap Γ Δ) :
    ∀ (φ : FOL.Formula L Γ) (h : QuantifierFree φ), QuantifierFree (renameFormula f φ h)
  | .eq .., _ | .rel .., _ | .tt, _ => trivial
  | .not φ, h => renameFormula_quantifierFree f φ h
  | .and φ ψ, h => ⟨renameFormula_quantifierFree f φ h.1, renameFormula_quantifierFree f ψ h.2⟩
  | .all .., h => False.elim h

private theorem eval_fiberTerm (M : FOL.Structure L) (ρ : ∀ i, M.carrier (Δ i))
    {s : L.S} (i : Fiber Δ s) :
    (Arrangement.fiberTerm i).eval M.toAlgebra ρ = fiberValue ρ i := by
  obtain ⟨i, hi⟩ := i
  subst s
  rfl

theorem eval_renameTerm (f : ContextMap Γ Δ) (M : FOL.Structure L)
    (ρ : ∀ i, M.carrier (Δ i)) {s : L.S} (t : EQ.Term L.toSignature Γ s) :
    (renameTerm f t).eval M.toAlgebra ρ = t.eval M.toAlgebra (restrict f ρ) := by
  induction t with
  | var i => exact eval_fiberTerm M ρ (f i)
  | app o args ih =>
    change M.op o (fun j => (renameTerm f (args j)).eval M.toAlgebra ρ) =
      M.op o (fun j => (args j).eval M.toAlgebra (restrict f ρ))
    rw [funext ih]

theorem holds_renameFormula (f : ContextMap Γ Δ) (M : FOL.Structure L)
    (ρ : ∀ i, M.carrier (Δ i)) :
    ∀ (φ : FOL.Formula L Γ) (h : QuantifierFree φ),
      (renameFormula f φ h).Holds M ρ ↔ φ.Holds M (restrict f ρ)
  | .eq t u, _ => by simp only [renameFormula, FOL.Formula.Holds, eval_renameTerm]
  | .rel r args, _ => by simp only [renameFormula, FOL.Formula.Holds, eval_renameTerm]
  | .tt, _ => Iff.rfl
  | .not φ, h => not_congr (holds_renameFormula f M ρ φ h)
  | .and φ ψ, h => and_congr (holds_renameFormula f M ρ φ h.1) (holds_renameFormula f M ρ ψ h.2)
  | .all .., h => False.elim h

theorem arrangement_quantifierFree [DecidableEq L.S] (a : Arrangement Γ) :
    QuantifierFree (a.formula (Sg := L)) := by
  unfold Arrangement.formula
  induction Arrangement.pairs Γ with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨by simp only [Arrangement.literal]; split <;> trivial, ih⟩

theorem holds_conjunction (qs : List (Query L Γ)) (M : FOL.Structure L)
    (ρ : ∀ i, M.carrier (Γ i)) :
    (Query.conjunction qs).val.Holds M ρ ↔ ∀ q ∈ qs, q.val.Holds M ρ := by
  induction qs with
  | nil => simp [Query.conjunction, FOL.Formula.Holds]
  | cons q qs ih =>
    change (q.val.Holds M ρ ∧ (Query.conjunction qs).val.Holds M ρ) ↔ _
    rw [ih]
    constructor
    · rintro ⟨hq, hqs⟩ p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hq
      · exact hqs p hp
    · exact fun h => ⟨h q List.mem_cons_self, fun p hp => h p (List.mem_cons_of_mem q hp)⟩

end Silmaril.Logic.Smt.NelsonOppen.Properties.Proofs

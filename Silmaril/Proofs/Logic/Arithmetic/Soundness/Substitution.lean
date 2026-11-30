module

public import Silmaril.Logic.Arithmetic.Completeness.FiniteBounds

@[expose] public section

namespace Silmaril.Proofs.Logic.Arithmetic.Soundness

open Silmaril.Logic.Arithmetic

variable {l m n : ℕ}

theorem term_rename_subst (t : Term l) (σ : Fin l → Term m) (ρ : Fin m → Fin n) :
    (t.subst σ).rename ρ = t.subst (fun i => (σ i).rename ρ) := by
  induction t <;> simp_all [Term.rename, Term.subst]

theorem term_subst_rename (t : Term l) (ρ : Fin l → Fin m) (σ : Fin m → Term n) :
    (t.rename ρ).subst σ = t.subst (σ ∘ ρ) := by
  induction t <;> simp_all [Term.subst, Term.rename, Function.comp_def]

theorem term_subst_subst (t : Term l) (σ : Fin l → Term m) (τ : Fin m → Term n) :
    (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
  induction t <;> simp_all [Term.subst]

theorem formula_subst_subst (p : Formula l) (σ : Fin l → Term m) (τ : Fin m → Term n) :
    (p.subst σ).subst τ = p.subst (fun i => (σ i).subst τ) := by
  induction p generalizing m n with
  | bot => rfl
  | equal s t => simp only [Formula.subst, term_subst_subst]
  | imp p q hp hq | conj p q hp hq | disj p q hp hq =>
    simp only [Formula.subst, hp, hq]
  | all p ih | ex p ih =>
    have h : (fun i => (Term.liftSubst σ i).subst (Term.liftSubst τ)) =
        Term.liftSubst (fun i => (σ i).subst τ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [Term.liftSubst, term_subst_rename, term_rename_subst, Function.comp_def]
    simp only [Formula.subst, ih, h]

theorem inst_subst_lift (p : Formula (l + 1)) (σ : Fin l → Term n) (t : Term n) :
    (p.subst (Term.liftSubst σ)).inst t = p.subst (Fin.cases t σ) := by
  rw [Formula.inst, formula_subst_subst]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [Term.liftSubst, Fin.cases_succ, Completeness.subst_shift]

theorem strictOrder_subst (s t : Term m) (σ : Fin m → Term n) :
    (Formula.strictOrder s t).subst σ = Formula.strictOrder (s.subst σ) (t.subst σ) := by
  have h (u : Term m) : u.shift.subst (Term.liftSubst σ) = (u.subst σ).shift := by
    simp [term_subst_rename, term_rename_subst, Term.liftSubst, Function.comp_def]
  simp only [Formula.strictOrder, Formula.subst, Term.subst, h]
  rfl

theorem numeral_assignment_lift (e : Assignment m) :
    Term.liftSubst (fun i => (Term.numeral (e i) : Term n)) =
      Fin.cases (.var 0) (fun i => Term.numeral (e i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact Completeness.numeral_rename (e j) Fin.succ

end Silmaril.Proofs.Logic.Arithmetic.Soundness

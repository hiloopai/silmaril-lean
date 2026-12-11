module

public import Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness.Equality

/-! The quotient of terms by provable equality is a nonempty Tarski countermodel. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

open Silmaril.Logic.Institution.Examples.UFOL
open Silmaril.Consequence.FirstOrder

variable {S : Signature} {k l m : ℕ}

namespace Theory

variable (T : Theory S k)

def cls : Term S k → Quotient T.setoid := Quotient.mk _

theorem cls_eq (s t : Term S k) : T.cls s = T.cls t ↔ T.mem (.eq s t) := Quotient.eq

variable [Infinite (S.Op 0)]

noncomputable def model : Structure S where
  carrier := Quotient T.setoid
  nonempty := ⟨T.cls (constant (Classical.arbitrary _))⟩
  op o xs := T.cls (.app o fun i => (xs i).out)
  rel r xs := T.mem (.rel r fun i => (xs i).out)

theorem evalTerm (σ : Fin l → Term S k) (t : Term S l) :
    t.eval T.model (T.cls ∘ σ) = T.cls (t.subst σ) := by
  induction t with
  | var => rfl
  | app o xs ih =>
    simp only [Term.subst, Term.eval, ih]
    apply (T.cls_eq _ _).mpr
    exact T.app o fun i => (T.cls_eq _ _).mp (Quotient.out_eq _)

theorem truth (σ : Fin l → Term S k) (p : Formula S l) :
    p.Holds T.model (T.cls ∘ σ) ↔ T.mem (p.subst σ) := by
  induction p with
  | eq a b =>
    rw [Formula.Holds, T.evalTerm, T.evalTerm]
    exact T.cls_eq _ _
  | rel r xs =>
    simp only [Formula.Holds, T.evalTerm, Formula.subst]
    have e i : T.mem (.eq (T.cls ((xs i).subst σ)).out ((xs i).subst σ)) :=
      (T.cls_eq _ _).mp (Quotient.out_eq _)
    exact ⟨T.rel r e, T.rel r fun i => T.symm (e i)⟩
  | tt => exact ⟨fun _ => T.tt, fun _ => trivial⟩
  | not p ih => exact (not_congr (ih σ)).trans (T.neg _).symm
  | and p q ih iq => exact (and_congr (ih σ) (iq σ)).trans (T.conj _ _).symm
  | all p ih =>
    have inst (t : Term S k) : p.Holds T.model (Fin.cons (T.cls t) (T.cls ∘ σ)) ↔
        T.mem ((p.subst (liftSubst σ)).inst t) := by
      have e : Fin.cons (α := fun _ => T.model.carrier) (T.cls t) (T.cls ∘ σ) = T.cls ∘ Fin.cases t σ :=
        funext (Fin.cases rfl (fun _ => rfl))
      rw [e, Sub.subst_inst]
      exact ih _
    rw [Formula.Holds, Formula.subst, T.all]
    exact ⟨fun h t => (inst t).mp (h _),
      fun h x => Quotient.inductionOn x (fun t => (inst t).mpr (h t))⟩

end Theory

variable [∀ n, DecidableEq (S.Op n)] [∀ n, DecidableEq (S.Rel n)]

theorem countermodel [Infinite (S.Op 0)] [Countable (Formula S k)] {g : List (Formula S k)}
    {a : Formula S k} (hn : ¬ Proves g a) : ∃ M, ¬ (ND.Seq.mk k g a).ValidIn M := by
  obtain ⟨T, hg, ha⟩ := saturate hn
  have h (p : Formula S k) : p.Holds T.model (T.cls ∘ Term.var) ↔ T.mem p := by
    rw [T.truth, Sub.id_form]
  exact ⟨T.model, fun hv => ha ((h a).mp (hv _ fun p hp => (h p).mpr (hg p hp)))⟩

end Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

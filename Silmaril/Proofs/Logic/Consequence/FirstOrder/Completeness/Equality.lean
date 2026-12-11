module

public import Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness.Saturation

/-! Equations in a saturated theory yield a congruence on terms and preserve every relation. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

open Silmaril.Logic.Institution.Examples.UFOL
open Silmaril.Consequence.FirstOrder

variable {S : Signature} {k l m : ℕ}

namespace Theory

variable (T : Theory S k) {a b c : Term S k}

theorem symm (h : T.mem (.eq a b)) : T.mem (.eq b a) := by
  have he := T.subst (.eq (.var 0) a.shift) h
  simp only [Formula.inst, Formula.subst, Term.subst, Fin.cases_zero, Sub.inst_shift] at he
  exact he (T.refl a)

theorem trans (h : T.mem (.eq a b)) (hc : T.mem (.eq b c)) : T.mem (.eq a c) := by
  have he := T.subst (.eq a.shift (.var 0)) hc
  simp only [Formula.inst, Formula.subst, Term.subst, Fin.cases_zero, Sub.inst_shift] at he
  exact he h

def setoid : Setoid (Term S k) where
  r a b := T.mem (.eq a b)
  iseqv := ⟨T.refl, T.symm, T.trans⟩

variable {n : ℕ} {xs ys : Fin n → Term S k}

/-- Change one argument at a time. Replacing a specific occurrence uses
a formula with exactly that position bound to the new variable. -/
private def hole (xs : Fin n → Term S k) (i : Fin n) (j : Fin n) : Term S (k + 1) :=
  if j = i then .var 0 else (xs j).shift

private theorem hole_subst (xs : Fin n → Term S k) (i : Fin n) (t : Term S k) :
    (fun j => (hole xs i j).subst (Fin.cases t Term.var)) = Function.update xs i t := by
  funext j
  by_cases he : j = i
  · subst j
    simp [hole, Term.subst]
  · simp [hole, he, Sub.inst_shift]

private theorem transport (P : (Fin n → Term S k) → Prop)
    (step : ∀ zs i a, T.mem (.eq (zs i) a) → P zs → P (Function.update zs i a))
    (h : ∀ i, T.mem (.eq (xs i) (ys i))) (hp : P xs) : P ys := by
  let mix (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then ys i else xs i
  have run (s : Finset (Fin n)) : P (mix s) := by
    induction s using Finset.induction_on with
    | empty => simpa [mix] using hp
    | insert i s hi ih =>
      have he : mix (insert i s) = Function.update (mix s) i (ys i) := by
        funext j
        by_cases hj : j = i <;> simp [mix, hj]
      rw [he]
      exact step _ i (ys i) (by simpa [mix, hi] using h i) ih
  simpa [mix] using run Finset.univ

theorem app (o : S.Op n) (h : ∀ i, T.mem (.eq (xs i) (ys i))) :
    T.mem (.eq (.app o xs) (.app o ys)) := by
  refine T.transport (fun zs => T.mem (.eq (.app o xs) (.app o zs))) ?_ h (T.refl _)
  intro zs i a he hp
  have hh := T.subst (.eq (Term.app o xs).shift (.app o (hole zs i))) he
  simp only [Formula.inst, Formula.subst, Sub.inst_shift, Term.subst, hole_subst,
    Function.update_eq_self] at hh
  exact hh hp

theorem rel (r : S.Rel n) (h : ∀ i, T.mem (.eq (xs i) (ys i))) :
    T.mem (.rel r xs) → T.mem (.rel r ys) := by
  refine T.transport (fun zs => T.mem (.rel r zs)) ?_ h
  intro zs i a he hp
  have hh := T.subst (.rel r (hole zs i)) he
  simp only [Formula.inst, Formula.subst, hole_subst, Function.update_eq_self] at hh
  exact hh hp

end Theory

end Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

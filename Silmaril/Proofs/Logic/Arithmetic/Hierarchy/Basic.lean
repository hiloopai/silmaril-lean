module

public import Silmaril.Logic.Arithmetic.Hierarchy.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.Arithmetic.Hierarchy

open Silmaril.Logic.Arithmetic
open Silmaril.Logic.Arithmetic.Hierarchy

variable {n m level : ℕ} {q : Quantifier}

private theorem extend_comp_succ (e : Assignment n) (x : ℕ) : extend e x ∘ Fin.succ = e :=
  funext fun i => Fin.cases_succ i

theorem bounded_eval_toFormula (p : BoundedFormula n) (e : Assignment n) :
    p.toFormula.eval e ↔ p.Realize e := by
  induction p with
  | bot | equal => rfl
  | less s t => exact Formula.eval_below s t e
  | imp p q hp hq | conj p q hp hq | disj p q hp hq =>
    simp [BoundedFormula.toFormula, BoundedFormula.Realize, Formula.eval, hp, hq]
  | all t p hp | ex t p hp =>
    simp [BoundedFormula.toFormula, BoundedFormula.Realize, Formula.eval,
      Formula.eval_below, Term.eval, hp, extend_comp_succ]

private theorem extend_comp (e : Assignment m) (x : ℕ) (ρ : Fin n → Fin m) :
    extend e x ∘ Formula.liftRename ρ = extend (e ∘ ρ) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [extend, Formula.liftRename, Function.comp_def]

theorem bounded_realize_rename (p : BoundedFormula n) (ρ : Fin n → Fin m) (e : Assignment m) :
    (p.rename ρ).Realize e ↔ p.Realize (e ∘ ρ) := by
  induction p generalizing m with
  | bot | equal | less => simp [BoundedFormula.rename, BoundedFormula.Realize]
  | imp p q hp hq | conj p q hp hq | disj p q hp hq =>
    simp [BoundedFormula.rename, BoundedFormula.Realize, hp, hq]
  | all t p hp | ex t p hp =>
    simp [BoundedFormula.rename, BoundedFormula.Realize, hp, extend_comp]

private theorem holds_congr (q : Quantifier) {f g : ℕ → Prop} (h : ∀ x, f x ↔ g x) :
    q.holds f ↔ q.holds g := by
  cases q
  · exact exists_congr h
  · exact forall_congr' h

private theorem realizeBlock_congr (q : Quantifier) (e : Assignment n) (k : ℕ)
    {f g : Assignment (n + k) → Prop} (h : ∀ a, f a ↔ g a) :
    q.realizeBlock e k f ↔ q.realizeBlock e k g := by
  induction k with
  | zero => exact h e
  | succ k ih => exact ih (fun a => holds_congr q (fun x => h (extend a x)))

theorem eval_close (q : Quantifier) (e : Assignment n) (k : ℕ) (p : Formula (n + k)) :
    (q.close k p).eval e ↔ q.realizeBlock e k (fun a => p.eval a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine (ih (q.bind p)).trans (realizeBlock_congr q e k (fun a => ?_))
    cases q <;> rfl

private theorem realizeBlock_rename (q : Quantifier) (e : Assignment m)
    (ρ : Fin n → Fin m) (k : ℕ) (f : Assignment (n + k) → Prop) :
    q.realizeBlock e k (fun a => f (a ∘ Quantifier.liftRename ρ k)) ↔
      q.realizeBlock (e ∘ ρ) k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine (realizeBlock_congr q e k (fun a => holds_congr q (fun x => ?_))).trans
      (ih (fun a => q.holds (fun x => f (extend a x))))
    simp only [Quantifier.liftRename, extend_comp]

theorem prenex_eval_toFormula (p : Prenex q level n) (e : Assignment n) :
    p.toFormula.eval e ↔ p.Realize e := by
  induction p with
  | matrix p => exact bounded_eval_toFormula p e
  | block k p ih =>
    exact (eval_close _ e (k + 1) _).trans (realizeBlock_congr _ e (k + 1) ih)

theorem prenex_realize_rename (p : Prenex q level n) (ρ : Fin n → Fin m) (e : Assignment m) :
    (p.rename ρ).Realize e ↔ p.Realize (e ∘ ρ) := by
  induction p generalizing m with
  | matrix p => exact bounded_realize_rename p ρ e
  | block k p ih =>
    exact (realizeBlock_congr _ e (k + 1) (fun a => ih _ a)).trans
      (realizeBlock_rename _ e ρ (k + 1) _)

private theorem holds_constant (q : Quantifier) (p : Prop) : q.holds (fun _ => p) ↔ p := by
  cases q
  · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  · exact ⟨fun h => h 0, fun h _ => h⟩


theorem prenex_realize_pad (p : Prenex q level n) (e : Assignment n) :
    p.pad.Realize e ↔ p.Realize e := by
  induction p with
  | matrix p =>
    refine (holds_congr _ (fun x => ?_)).trans (holds_constant _ _)
    change (p.rename Fin.succ).Realize (extend e x) ↔ p.Realize e
    rw [bounded_realize_rename, extend_comp_succ]
  | block k p ih => exact realizeBlock_congr _ e (k + 1) ih

theorem prenex_realize_padDual (p : Prenex q level n) (e : Assignment n) :
    p.padDual.Realize e ↔ p.Realize e := by
  cases q <;>
    simp only [Prenex.padDual, Prenex.Realize, Quantifier.realizeBlock] <;>
    refine (holds_congr _ (fun x => ?_)).trans (holds_constant _ _) <;>
    change (p.rename Fin.succ).Realize (extend e x) ↔ p.Realize e <;>
    rw [prenex_realize_rename, extend_comp_succ]

private theorem holds_dual (q : Quantifier) (f : ℕ → Prop) :
    q.dual.holds (fun x => ¬ f x) ↔ ¬ q.holds f := by
  classical
  cases q
  · exact not_exists.symm
  · exact not_forall.symm

private theorem realizeBlock_dual (q : Quantifier) (e : Assignment n) (k : ℕ)
    (f : Assignment (n + k) → Prop) :
    q.dual.realizeBlock e k (fun a => ¬ f a) ↔ ¬ q.realizeBlock e k f := by
  induction k with
  | zero => rfl
  | succ k ih => exact (realizeBlock_congr q.dual e k (fun _ => holds_dual q _)).trans (ih _)

theorem prenex_realize_dual (p : Prenex q level n) (e : Assignment n) :
    p.dual.Realize e ↔ ¬ p.Realize e := by
  induction p with
  | matrix p => rfl
  | @block q k n width p ih =>
    cases q <;>
      exact (realizeBlock_congr _ e (width + 1) ih).trans
        (realizeBlock_dual _ e (width + 1) _)

end Silmaril.Proofs.Logic.Arithmetic.Hierarchy

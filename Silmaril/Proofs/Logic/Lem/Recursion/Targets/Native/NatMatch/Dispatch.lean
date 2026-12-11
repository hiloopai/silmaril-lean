module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
open Core Indreln.Binders Pattern
variable {I : TypeModel} {F : Fragment} {k : Kind}
  (e : Arms F k) {g : Hom Data.fragment F} {M : Model F}
  (std : M.reduct g = Data.model) (δ : TyEnv 1) (f : Val δ k.type)

private def env (j : Nat) := ((emptyEnv δ).push f).push (a := .nat) j

private theorem fallback (j : Nat) :
    (e.dispatch g []).eval (M.sum Primitives.model) δ (env δ f (j + k.offset)) =
      e.step.eval M δ (((emptyEnv δ).push (a := .nat) j).push f) := by
  let r : Ren Fin.elim0 ((one k.type).push .nat) := fun i => i.elim0
  have hr : r.pull (env δ f (j + k.offset)) = emptyEnv δ := funext fun i => i.elim0
  simp only [Arms.dispatch, Term.eval, Term.eval_map, eval_rename]
  erw [hr]
  change e.step.eval M δ (((emptyEnv δ).push (a := .nat) (j + k.offset - k.offset)).push f) = _
  rw [Nat.add_sub_cancel]

include std in
private theorem row (n : Nat) (i : Fin k.offset) (is : List (Fin k.offset)) :
    (e.dispatch g (i :: is)).eval (M.sum Primitives.model) δ (env δ f n) =
      if n = i.val then (e.base i).eval M δ ((emptyEnv δ).push f)
      else (e.dispatch g is).eval (M.sum Primitives.model) δ (env δ f n) := by
  have dc : (M.sum Primitives.model).reduct (g.comp Hom.left) = Data.model := std
  have hr : (Directives.Inline.shift (one k.type) .nat).pull (env δ f n) = (emptyEnv δ).push f :=
    funext fun i => Fin.cases rfl (fun j => j.elim0) i
  simp only [Arms.dispatch, Term.eval, Term.eval_map, dc, eval_rename]
  erw [hr]
  change (if decide (n = i.val) then _ else _) = _
  simp only [decide_eq_true_eq]
  rfl

private theorem pin (n : Nat) :
    k.pin n ((e.operator g).value (M.sum Primitives.model) δ f) =
      k.pin n ((e.dispatch g (List.finRange k.offset)).eval (M.sum Primitives.model) δ (env δ f n)) := by
  cases k <;> rfl

private theorem ext {x y : Val δ k.type} (h : ∀ n, k.pin n x = k.pin n y) : x = y := by
  cases k with
  | «repeat» => exact funext h
  | generate => exact funext fun b => funext fun n => congrFun (h n) b
  | square =>
    funext m a b n
    exact congrFun (congrFun (congrFun (h n) m) a) b

include std

theorem operator_small (i : Fin k.offset) :
    k.pin i ((e.operator g).value (M.sum Primitives.model) δ f) = e.small M δ f i := by
  have hit (is : List (Fin k.offset)) (hi : i ∈ is) :
      (e.dispatch g is).eval (M.sum Primitives.model) δ (env δ f i) =
        (e.base i).eval M δ ((emptyEnv δ).push f) := by
    induction is with
    | nil => cases hi
    | cons a is ih =>
      rw [row e std]
      by_cases eq : i = a
      · subst a; rw [ite_eq_left rfl]
      · rw [ite_eq_right (fun h => eq (Fin.ext h))]
        exact ih ((List.mem_cons.mp hi).resolve_left eq)
  rw [pin e, hit _ (List.mem_finRange i)]
  rfl

theorem operator_large (j : Nat) :
    k.pin (j + k.offset) ((e.operator g).value (M.sum Primitives.model) δ f) = e.large M δ f j := by
  have miss (is : List (Fin k.offset)) :
      (e.dispatch g is).eval (M.sum Primitives.model) δ (env δ f (j + k.offset)) =
        e.step.eval M δ (((emptyEnv δ).push (a := .nat) j).push f) := by
    induction is with
    | nil => exact fallback e δ f j
    | cons a is ih => rw [row e std, ite_eq_right (by have := a.isLt; omega), ih]
  rw [pin e, miss]
  rfl

theorem fixed_iff :
    f = (e.operator g).value (M.sum Primitives.model) δ f ↔ e.Solves M δ f := by
  constructor
  · intro eq
    exact ⟨fun i => (congrArg (k.pin i) eq).trans (operator_small e std δ f i),
      fun j => (congrArg (k.pin (j + k.offset)) eq).trans (operator_large e std δ f j)⟩
  · intro sol
    refine ext δ fun n => ?_
    if h : n < k.offset then
      exact (sol.1 ⟨n, h⟩).trans (operator_small e std δ f ⟨n, h⟩).symm
    else
      obtain ⟨j, rfl⟩ : ∃ j, n = j + k.offset := ⟨n - k.offset, by omega⟩
      exact (sol.2 j).trans (operator_large e std δ f j).symm

end Silmaril.Logic.Lem.Recursion.NatMatch.Proofs

module

public import Silmaril.Logic.Lem.Recursion.Spine.Group
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Terms

public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Proofs

open Core

variable {n : Nat} {F : Fragment} {a t : Ty n} {I : TypeModel} {δ : TyEnv n}

private theorem same_at (p : Focus a t) {xs : List (Val δ a)} {u v k : Val δ t}
    (hu : p.At xs u k) (hv : p.At xs v k) : p.At xs u v := by
  induction p with
  | here => exact hu.trans hv.symm
  | next _ _ ih => exact fun x => ih (hu x) (hv x)

variable {e : Arms F a t} (q : Compiled e) (M : Model F)

theorem correct : q.implementation M = q.reference M := by
  funext _ sym δ
  cases sym
  apply congrArg e.pos.diagonal
  funext xs
  exact congrFun ((q.group.evalStructural_eq q.checked M δ).trans
    (q.group.evalWF_eq M δ _ _).symm) ⟨0, xs⟩

private theorem solves (δ : TyEnv n) :
    q.group.Solves M (q.group.evalStructural q.checked M δ) := by
  rw [q.group.evalStructural_eq]
  exact (q.group.structural_total q.checked M δ).solves

variable (N : Model (F.sum (decl t))) (δ : TyEnv n)

/-- Only agreement on the tail is needed, even when other arguments
are computed from the head or from answers to other recursive calls. -/
private theorem unfold_nil :
    e.value N δ [] = q.table (N.reduct Hom.left) δ [] := by
  have h := congrFun (solves q (N.reduct Hom.left) δ) ⟨0, []⟩
  rw [Arms.value, ← q.nil, Term.value, Term.eval_map]
  exact h

private theorem unfold_cons (x : Val δ a) (xs : List (Val δ a))
    (ok : e.pos.At xs (N _ (.inr .fresh) δ) (q.table (N.reduct Hom.left) δ xs)) :
    e.value N δ (x :: xs) = q.table (N.reduct Hom.left) δ (x :: xs) := by
  let η := (((emptyEnv δ).push x).push (a := .list a) xs).push (q.table (N.reduct Hom.left) δ xs)
  have h := eval q.cons N η ok
  exact h.trans (congrFun (solves q (N.reduct Hom.left) δ) ⟨0, x :: xs⟩)

theorem valid : e.Valid (M.sum (q.implementation M)) := by
  intro δ xs
  cases xs with
  | nil =>
    rw [unfold_nil q]
    exact at_diagonal e.pos (q.table M δ) []
  | cons x xs =>
    rw [unfold_cons q _ _ _ _ (at_diagonal e.pos (q.table M δ) xs)]
    exact at_diagonal e.pos (q.table M δ) _

theorem unique (h : e.Valid N) : N.reduct Hom.right = q.implementation (N.reduct Hom.left) := by
  funext _ sym δ
  cases sym
  apply at_ext e.pos
  intro xs
  apply same_at e.pos _ (at_diagonal e.pos (q.table (N.reduct Hom.left) δ) xs)
  induction xs with
  | nil => rw [← unfold_nil]; exact h δ []
  | cons x xs ih => rw [← unfold_cons q N δ x xs ih]; exact h δ (x :: xs)

end Silmaril.Logic.Lem.Recursion.Spine.Proofs

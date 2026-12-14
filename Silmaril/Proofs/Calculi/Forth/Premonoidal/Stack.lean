module

public import Silmaril.Calculi.Forth.Premonoidal.Stack.Defs

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Data.Proofs
open Typed

variable {A P T : Type} {S : Spec A P T} {t : T} {i s : Shape T}

theorem eq_empty (xs : Stack S []) : xs = empty := by
  obtain ⟨_, h⟩ := xs
  cases h
  rfl

theorem cons_pop (xs : Stack S (t :: i)) : cons xs.pop.1 xs.pop.2 = xs := by
  obtain ⟨_, h⟩ := xs
  cases h
  rfl

theorem append_val (xs : Stack S i) (ys : Stack S s) :
    (append xs ys).val = xs.val ++ ys.val := by
  induction i with
  | nil => rw [eq_empty xs]; rfl
  | cons t i ih =>
    rw [← cons_pop xs]
    change xs.pop.1.val :: (append xs.pop.2 ys).val = xs.pop.1.val :: (xs.pop.2.val ++ ys.val)
    rw [ih]

theorem cut_append (xs : Stack S i) (ys : Stack S s) :
    cut i s (append xs ys) = (ys, xs) := by
  induction i with
  | nil => rw [eq_empty xs]; rfl
  | cons t i ih =>
    change (let (u, v) := cut i s (append xs.pop.2 ys); (u, cons xs.pop.1 v)) = _
    rw [ih]
    exact congrArg (Prod.mk ys) (cons_pop xs)

theorem append_cut (xs : Stack S (i ++ s)) :
    append (cut i s xs).2 (cut i s xs).1 = xs := by
  induction i with
  | nil => rfl
  | cons t i ih =>
    change cons xs.pop.1 (append (cut i s xs.pop.2).2 (cut i s xs.pop.2).1) = _
    rw [ih, cons_pop]

end Silmaril.Calculi.Forth.Premonoidal.Data.Proofs

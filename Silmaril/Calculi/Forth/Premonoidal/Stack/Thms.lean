module

public import Silmaril.Calculi.Forth.Premonoidal.Stack.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Stack

/-! # Exact reconstruction across a typed stack cut -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Data
open Typed
variable {A P T : Type} {S : Spec A P T} {t : T} {i s : Shape T}

theorem eq_empty (xs : Stack S []) : xs = empty := Proofs.eq_empty xs

@[simp] theorem cons_pop (xs : Stack S (t :: i)) : cons xs.pop.1 xs.pop.2 = xs :=
  Proofs.cons_pop xs

@[simp] theorem append_val (xs : Stack S i) (ys : Stack S s) :
    (append xs ys).val = xs.val ++ ys.val := Proofs.append_val xs ys

@[simp] theorem cut_append (xs : Stack S i) (ys : Stack S s) :
    cut i s (append xs ys) = (ys, xs) := Proofs.cut_append xs ys

@[simp] theorem append_cut (xs : Stack S (i ++ s)) :
    append (cut i s xs).2 (cut i s xs).1 = xs := Proofs.append_cut xs

end Silmaril.Calculi.Forth.Premonoidal.Data

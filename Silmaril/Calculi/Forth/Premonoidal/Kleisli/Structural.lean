module

public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Framing

/-! # Concrete meaning of the pure structural maps -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Concrete
open Typed CategoryTheory Data
variable {A P T : Type} {S : Spec A P T} {s : Shape T} {a b : T}

theorem dup_apply (x : Stack S [a]) (y : Stack S s) :
    StackOp.dup.apply (append x y).val = .ok (append ((stackLayout S).dup a x) y).val := by
  rw [← cons_pop x, eq_empty x.pop.2]
  rfl

theorem drop_apply (x : Stack S [a]) (y : Stack S s) :
    StackOp.drop.apply (append x y).val = .ok (append ((stackLayout S).drop a x) y).val := by
  rw [← cons_pop x, eq_empty x.pop.2]
  rfl

theorem swap_apply (x : Stack S [a, b]) (y : Stack S s) :
    StackOp.swap.apply (append x y).val = .ok (append ((stackLayout S).swap a b x) y).val := by
  rw [← cons_pop x, ← cons_pop x.pop.2, eq_empty x.pop.2.pop.2]
  rfl

end Silmaril.Calculi.Forth.Premonoidal.Concrete

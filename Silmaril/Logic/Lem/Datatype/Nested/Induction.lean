module

public import Silmaril.Logic.Lem.Datatype.Nested.Operators
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Induction

/-! # Induction across every instantiation of a nested unary type -/

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Family.Realizes
open Core
variable {S : Family} {D : TypeModel} (h : S.Realizes D) (δ : TyEnv 1)

/-- Each child is smaller as a tree even if its level increases. -/
theorem inductionOn (P : (n : Nat) → S.Value D δ n → Prop)
    (base : ∀ x, P 0 x)
    (step : ∀ n c xs, (∀ j, P _ (xs j)) → P (n+1) (h.make δ n c xs))
    (n : Nat) (x : S.Value D δ n) : P n x :=
  Proofs.inductionOn h δ P base step n x

theorem fold_unique {R : Nat → Type} (base : (δ 0).carrier → R 0) (step : Branches S R)
    (f : ∀ n, S.Value D δ n → R n) (init : ∀ x, f 0 x = base x)
    (eqn : ∀ n c xs, f (n+1) (h.make δ n c xs) = step n c (fun j => f _ (xs j))) :
    f = h.fold δ base step := Proofs.fold_unique h δ base step f init eqn

end Silmaril.Logic.Lem.Datatype.Nested.Family.Realizes

module

public import Silmaril.Logic.Lem.Datatype.Nested.Operators

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Family.Proofs
open Core
variable {S : Family} {D : TypeModel} (h : S.Realizes D) (δ : TyEnv 1)

theorem inductionOn (P : (n : Nat) → S.Value D δ n → Prop)
    (base : ∀ x, P 0 x)
    (step : ∀ n c xs, (∀ j, P _ (xs j)) → P (n+1) (h.make δ n c xs))
    (n : Nat) (x : S.Value D δ n) : P n x := by
  let e := fun k => h.levels δ k (.param 0)
  have go (k) (t : Tree S.layout (δ 0).carrier k) : P k ((e k).symm t) := by
    induction t with
    | value => exact base _
    | @node l c ts ih =>
      let ys := fun j => (e _).symm (ts j)
      have same : (fun j => e _ (ys j)) = ts := funext fun j => (e _).apply_symm_apply _
      exact (congrArg (fun us => P (l+1) ((e _).symm (.node c us))) same).mp (step l c ys ih)
  exact (congrArg (P n) ((e n).symm_apply_apply x)).mp (go n (e n x))

theorem fold_unique {R : Nat → Type} (base : (δ 0).carrier → R 0) (step : Realizes.Branches S R)
    (f : ∀ n, S.Value D δ n → R n) (init : ∀ x, f 0 x = base x)
    (eqn : ∀ n c xs, f (n+1) (h.make δ n c xs) = step n c (fun j => f _ (xs j))) :
    f = h.fold δ base step := by
  funext n x
  refine inductionOn h δ (fun k y => f k y = h.fold δ base step k y) init ?_ n x
  intro k c xs ih
  rw [eqn, h.fold_make]
  exact congrArg (step k c) (funext ih)

end Silmaril.Logic.Lem.Datatype.Nested.Family.Proofs

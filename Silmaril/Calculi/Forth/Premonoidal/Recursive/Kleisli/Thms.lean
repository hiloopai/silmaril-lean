module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Kleisli.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Space

/-! # The categorical solution in the Kleisli model -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open Typed Concrete CategoryTheory CategoryTheory.Limits

variable {A N P T : Type} (S : Spec A P T) (sig : Signatures N T) (o : Shape T)
  (m : Type → Type) [Monad m] [LawfulMonad m]

/-- Arbitrary control coproducts exist here without a bound on saved frames. -/
noncomputable def spaceColimit : IsColimit (space S sig o m) :=
  Cofan.IsColimit.mk _ dispatch Proofs.dispatch_fac Proofs.dispatch_uniq

variable {S sig o m} {d : Dictionary A N P} (M : Model S ((stackLayout S).lift (J m)))
  (b : Bodies S sig d) [Elgot.Iterate m] {ws : Code A N P} {i : Shape T}

/-- The categorical iterator computes the monad's own iteration on the dependent sum. -/
theorem closed_of (f : HasType S sig ws i o) (x : Stack S i) :
    (closed M b (spaceColimit S sig o m) f).of x = Elgot.iter (next M b) ⟨point f .stop, x⟩ :=
  Proofs.closed_of M b _ f x

end Silmaril.Calculi.Forth.Premonoidal.Recursive

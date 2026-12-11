module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Written.Inputs.Combine

/-! # Exact operand plans and policy laws at the selected extension -/

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs
open Elaboration Development Library.Lists
open Lem.Standard.Denotation.Whole (inputLaw ReferenceAt)
variable {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication} {t : Surface.Target}
  {e : Extension w v} {P : InstallPolicy}

/-- Fresh-reference pinning at this one key suffices. The interpretation
of older symbols may change. -/
theorem at_inputs (ref : ReferenceAt P Unfoldr.key)
    (x : Reconstruction.Whole.Installation (Contract t) e s d pub) (hx : Aligned t x)
    (opaqueKey : v.bodyAt Unfoldr.key = none) : inputLaw P (candidate t) x :=
  Proofs.at_inputs ref x hx opaqueKey

/-- The original formals, the type parameter count or the placement
of the recursive name in the plan's locals separate the three rules. -/
theorem disjoint {plan : Reconstruction.Whole.Plan d}
    (a : Source.Written.Curried.all t e s d pub plan) (u : Contract t e s d pub plan) : False :=
  Proofs.disjoint a u

/-- The pinned law contains the original tree and alignment at
the permitted runtime input. -/
theorem recovers (x : Reconstruction.Whole.Installation (contract t) e s d pub)
    (ok : inputLaw pinned (meaning t) x) : law t x :=
  Proofs.recovers x ok

theorem lift (x : Reconstruction.Whole.Installation (contract t) e s d pub) (ok : law t x)
    (standard : ∀ a : Reconstruction.Whole.Installation (Source.Written.Curried.all t) e s d pub,
      Source.Written.Curried.Matches t a → inputLaw pinned (Source.Written.Inputs.meaning t) a)
    (opaqueKey : Unfoldr.selected s d.val → v.bodyAt Unfoldr.key = none) :
    inputLaw pinned (meaning t) x :=
  Proofs.lift x ok standard opaqueKey

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs

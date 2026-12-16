module

public import Silmaril.SSA.Refinement.UniformDer.Example.Defs
import Silmaril.Proofs.SSA.Refinement.UniformDer.Example

/-!
# A name-losing, divergent example on the standard heap

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ForgetLocation

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

/-- The square is derivable by product beta with precisely the standard laws. -/
theorem squareDer (b : Bool) : Der (.eqLab b (.prod K K) left right M) :=
  Proofs.squareDer b

/-- The unmodified uniformity rule applies, at either flag. -/
theorem loopDer (b : Bool) : Der (.eqLab b K loopL loopR M) :=
  Proofs.loopDer b

/-- Even the empty heap admits a location that the map forgets. -/
theorem losesName : ¬ erase.KeepsNames M :=
  Proofs.losesName

/-- Both feedbacks diverge silently for every location. -/
theorem divergent (x : ℕ) : loopL.den () x = ⊥ ∧ loopR.den () x = ⊥ :=
  Proofs.divergent x

/-- Inner soundness also gives the premises of `pool_and_runs_of_teq`. -/
theorem typedLoop : CEqLab (teqEq ℕ) K loopL loopR M :=
  CEq.sound_std_teq (j := .lab _ _ _ _) (loopDer false).toOn

end SSA.Designated.SC.Std.ForgetLocation

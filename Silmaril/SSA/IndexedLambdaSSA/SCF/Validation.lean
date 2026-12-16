module

public import Silmaril.SSA.IndexedLambdaSSA.SCF.Thms
public import Silmaril.SSA.MLIR.SCF.LetIter.LambdaSSA
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Decidable

/-!
# Sufficient checks for a proposed lowering of the SCF region view

Both checks compare ordinary LetIter trees. For a single-exit region the
check first encodes both the candidate and the reference compilation.
Opcode equality must be decidable. No oracle for program equivalence is used.
-/

namespace Silmaril.SSA.IndexedLambdaSSA.SCF

open Silmaril.Isotope
open Silmaril.Isotope.Institution.Observational
open Silmaril.Isotope.Morphism
open Silmaril.MLIR.SCF.LetIter (RegionLoop)
open LetIter.LocallyNameless (Tm)

universe u v w

variable {Φ : Type u} {n : Nat}

public section

variable {p : Profile}

@[expose] def encode (r : SSAIter.ScopedRegion Φ 1 n) : Tm Empty Φ n :=
  SSAIter.encodeSingle r.val r.property

variable [DecidableEq Φ] (r : RegionLoop Φ n)

@[nospecialize] def validateIter (a : Iter p Empty Φ n) : Bool := decide (a.expand = r.lower)

theorem validateIter_iff (a : Iter p Empty Φ n) :
    validateIter r a = true ↔ a.expand = r.lower := decide_eq_true_iff

theorem validateIter_sound (a : Iter p Empty Φ n) (h : validateIter r a = true)
    (M : Model.{u,v,w} Φ n) : iterBeh M a.expand = r.observe M := by
  rw [(validateIter_iff r a).mp h, RegionLoop.observe_eq_iterBeh]

@[nospecialize] def validateRegion (a : Observations.Scoped p Φ 1 n) : Bool :=
  decide (encode ((Observations.scopedSplit p Φ 1 n).expand a) = encode r.compile)

theorem validateRegion_iff (a : Observations.Scoped p Φ 1 n) :
    validateRegion r a = true ↔
      encode ((Observations.scopedSplit p Φ 1 n).expand a) = encode r.compile :=
  decide_eq_true_iff

theorem validateRegion_obs (a : Observations.Scoped p Φ 1 n) (h : validateRegion r a = true) :
    LambdaSSA.Region.Obs.{u,v,w} a.val.expand r.compile.val := by
  apply (SSAIter.encodeSingle_obs_iff a.2 r.compile.2).mp
  change Tm.Obs (encode ((Observations.scopedSplit p Φ 1 n).expand a)) (encode r.compile)
  rw [(validateRegion_iff r a).mp h]; exact Tm.Obs.refl _

/-- Acceptance preserves and reflects every observation, adding only the unique exit label. -/
theorem validateRegion_sound (a : Observations.Scoped p Φ 1 n) (h : validateRegion r a = true)
    (M : Model.{u,v,w} Φ n) :
    ssaBeh 1 M ((Observations.scopedSplit p Φ 1 n).expand a) =
      Observation.mapValue (fun value => ((0 : Nat), value)) '' r.observe M := by
  rw [← r.ssaBeh_compile M]
  exact ssaBeh_eq_of_obs (validateRegion_obs r a h) M

theorem validateIter_quote (p : Profile) : validateIter r (Iter.quote p r.lower) = true :=
  (validateIter_iff r _).mpr (Iter.expand_quote p _)

theorem validateRegion_quote (p : Profile) :
    validateRegion r ((Observations.scopedSplit p Φ 1 n).quote r.compile) = true :=
  (validateRegion_iff r _).mpr (congrArg encode ((Observations.scopedSplit p Φ 1 n).expand_quote _))

end

end Silmaril.SSA.IndexedLambdaSSA.SCF

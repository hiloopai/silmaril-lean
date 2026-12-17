module

public import Silmaril.SSA.Refinement.UniformSwap.CheckedCuts.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankBound.Thms
public import Silmaril.SSA.Refinement.UniformReserve.Fresh.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Example

/-!
# A standard-heap client of the checkpoint rule

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformSwap

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open UniformReserve UniformReserve.Fresh
open ForgetLocation (void)
open Nom Pool SepAlg Pool.UniformSwap
open scoped Pointwise ProdAlg

/-- The ID passed back is fresh on each iteration and already joined. -/
theorem joined_source (γ : (model ℕ).env []) (x : (model ℕ).lab key) :
    Joined ∅ (source.den γ x) :=
  Proofs.joined_source γ x

/-- Recheck the projected round with the fork–join law on runs.
The earlier square supplies safety, not the deadlock test. -/
theorem square_on_runs : UniformDer.Square (RunOrder.SC.Std.poolEq ℕ) K M K source target erase :=
  Proofs.square_on_runs

/-- Apply marked checkpoints to the released changing-ID example. -/
theorem loop_on_runs : CEqLab (RunOrder.SC.Std.poolEq ℕ) K loopL loopR M :=
  Proofs.loop_on_runs

/-- Independently discharge the ordinal guard on the two premise
terms, using the indexed simulation of fork–join. -/
theorem no_drop : Ref.UniformSwap.NoRankDrop M left right :=
  Proofs.no_drop

end SSA.Designated.SC.Std.UniformSwap

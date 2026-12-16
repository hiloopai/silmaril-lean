module

public import Silmaril.SSA.Refinement.UniformReserve.Fresh.Defs
import Silmaril.Proofs.SSA.Refinement.UniformReserve.Fresh

/-!
# Uniformity when the hidden thread ID changes each round

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve.Fresh

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

/-- No names of the chosen preimage are required at the target. -/
theorem onto : Onto erase M K := Proofs.onto

theorem step : Fixed ℕ (.lab .part (.prod K M) source M) := Proofs.step

/-- The intermediate comparison retains the thread nodes. -/
theorem inner : Fixed ℕ (.eqLab false (.prod K K) left via M) := Proofs.inner

/-- Project the fresh ID, then eliminate the empty child at the outer flag. -/
theorem square : Fixed ℕ (.eqLab true (.prod K K) left right M) := Proofs.square

/-- Pool equality suffices for both directions of `histories_of_pool`. -/
theorem poolLoop : CEqLab (poolEq ℕ) K loopL loopR M := Proofs.poolLoop

end SSA.Designated.SC.Std.UniformReserve.Fresh

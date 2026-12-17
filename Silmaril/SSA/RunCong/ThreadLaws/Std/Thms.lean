module

public import Silmaril.SSA.RunCong.ThreadLaws.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms

/-!
Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril specialization
of the thread laws to his standard heap, 17 December 2026.
-/

public section

namespace SSA.Designated.SC.Std

open SSA.Std SSA.Designated.Ref

/-- The standard machine discharges all five model assumptions of the run thread laws. -/
theorem poolThreadLaws_std_runs {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] :
    PoolThreadLawsRuns (thr 𝔸) (effSem 𝔸) (eff 𝔸) :=
  poolThreadLaws_runs equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked (effSem 𝔸) (eff 𝔸)

end SSA.Designated.SC.Std

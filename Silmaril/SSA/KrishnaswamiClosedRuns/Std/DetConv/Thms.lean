module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.EffRConv.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.Compatibility.Thms

/-! Silmaril's discharge of Neel Krishnaswami's §7.13 (C) on the standard SC heap. -/

public section

namespace SSA.V4b3f8f5b.SC.Pool

open Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Every refinement below a nondiverging deterministic thread reverses
on the standard SC heap. This is the author's exact (C), including all result types. -/
theorem DetConv.standard : DetConv (model A).Mt (thr A).sem :=
  DetConv.of_single Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul mt_not_blocked (fun _ h => DetR.standard_iff.mp h)

end SSA.V4b3f8f5b.SC.Pool

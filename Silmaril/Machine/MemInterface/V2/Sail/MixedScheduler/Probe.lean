module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.LockWord

/-! # Two intrinsically sorted regions with a lock input
These are new negative clients of the pinned scheduler. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

/-- Acquire the supplied lock. Then either destroy it or acquire it again. -/
noncomputable def probe (destroy : Bool) :
    SSA.Ref.CTm (SSA.Std.thr Nat) [SSA.Ty.base SSA.Std.SBase.lck] (.arr .unit) .reg :=
  .acquire (.var .z) (if destroy then .destroy (.var .z) (.app .stoup .unit)
    else .acquire (.var .z) (.app .stoup .unit))

/-- The environment supplies a live free mutex and no data. -/
noncomputable def probeStart (destroy : Bool) : SSA.RAModelBridge.Config Nat PUnit :=
  ⟨(SSA.St.init (SSA.Tree.forget ((probe destroy).den (PUnit.unit, (2 : Nat))))).setLock 2 .free,
   SSA.RAModelBridge.Memory.initial SSA.Heap.empty, {0, 2}⟩

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

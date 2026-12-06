module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Routed.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked.Projection

open Core Core.Dynamics Core.MemoryTrace.IntSlot Guard Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {fuel : Nat} {q : Selected p fuel} {slot : Initializer.SlotRun p.global file seed base}

def entry (_ : Projection q slot) : State := q.entry base slot.id slot.addr slot.memory

def readback (a : Projection q slot) (final : Mem.Concrete.State) : State :=
  returnReady (q.body.spine.result a.initValue) final

/-- Ranks are assigned to the linked steps before projecting the Raw trace. -/
def Links (a : Projection q slot) (tid : Nat) (labels : Labels) (final : Mem.Concrete.State) : Prop :=
  RoutedSegmentPlan a.carrier file labels slot.id slot.addr a.entry a.carrier.initial
    (Carrier.rows (a.fixed tid)) (a.readback final)

/-- Agreement for these choices on this projection, not transport of an
upstream witness. Only the two active selectors are characterized. -/
structure Agreement (a : Projection q slot) (tid : Nat) (labels : Labels) (w : Choices (a.rows.length+1))
    (final : Mem.Concrete.State) : Prop where
  links : a.Links tid labels final
  guardRf : w.rf a.guardRank = a.guardSource
  resultRf : w.rf a.resultRank = a.armRank
  reads : (a.serial tid).reads = [(a.guardRank,q.body.spine.last a.initValue),
    (a.resultRank,q.body.spine.result a.initValue)]
  replay : RoutedReplay file labels slot.id slot.addr a.entry a.carrier.initial (a.carrier.ops (a.fixed tid))
    ((a.serial tid).reads.map Prod.snd) (a.readback final) (q.body.spine.result a.initValue)
  run : Core.MemoryTrace.Run file labels a.entry
    (List.replicate q.body.spine.stores.length "Store" ++ ["Load","Store","Load"])
    (definedReturn (q.body.spine.result a.initValue) final)
  footprint : Mem.Concrete.InitializedInt.Holds final slot.id slot.addr (q.body.spine.result a.initValue)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked.Projection

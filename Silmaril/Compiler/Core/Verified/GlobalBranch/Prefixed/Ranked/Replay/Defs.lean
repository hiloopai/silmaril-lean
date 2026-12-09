module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Ranked.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Routed.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked

open Core Core.Dynamics Core.MemoryTrace.IntSlot Guard Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (leftIndex rightIndex)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {q : Selected p} {s : CheckedSuffix q}
  {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {slot : Initializer.SlotRun p.global file seed base}

def Projection.leadingRank (a : Projection s slot) : Rank a.rows.length :=
  (leftIndex (left q a.prefixFits) (right s) ⟨0,by change 0 < 1; decide⟩).succ

def Projection.suffixRank (a : Projection s slot) (i : Fin (right s).length) : Rank a.rows.length :=
  (rightIndex (left q a.prefixFits) (right s) i).succ

def Projection.guardRank (a : Projection s slot) : Rank a.rows.length := a.suffixRank ⟨0,by change 0 < 4; decide⟩
def Projection.yesRank (a : Projection s slot) : Rank a.rows.length := a.suffixRank ⟨1,by change 1 < 4; decide⟩
def Projection.noRank (a : Projection s slot) : Rank a.rows.length := a.suffixRank ⟨2,by change 2 < 4; decide⟩
def Projection.resultRank (a : Projection s slot) : Rank a.rows.length := a.suffixRank ⟨3,by change 3 < 4; decide⟩

def Projection.armRank (a : Projection s slot) : Rank a.rows.length := if q.taken then a.yesRank else a.noRank

def Projection.entry (_a : Projection s slot) : State :=
  q.entry (slotEnv p base slot.id slot.addr) slot.memory

def Projection.Links (a : Projection s slot) (tid : Nat) (labels : Labels) (final : Mem.Concrete.State) : Prop :=
  RoutedSegmentPlan a.carrier file labels slot.id slot.addr a.entry a.carrier.initial
    (Carrier.rows (a.fixed tid)) (returnReady q.resultValue final)

/-- Reflected readouts at the two certified parent ranks and one Raw execution
of their local fitted carrier. The terminal response follows the routed plan. -/
structure Agreement (a : Projection s slot) (tid : Nat) (labels : Labels) (l : Linked a.carrier (a.fixed tid))
    (final : Mem.Concrete.State) : Prop where
  reads : l.reads = [(a.guardRank,q.value),(a.resultRank,q.resultValue)]
  replay : RoutedReplay file labels slot.id slot.addr a.entry a.carrier.initial (a.carrier.ops (a.fixed tid))
    (l.reads.map Prod.snd) (returnReady q.resultValue final) q.resultValue
  run : MemoryTrace.Run file labels a.entry ["Store","Load","Store","Load"] (definedReturn q.resultValue final)
  footprint : Mem.Concrete.InitializedInt.Holds final slot.id slot.addr q.resultValue

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked

module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.RankedCut.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Routed.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut

open Core Core.Dynamics Skeleton Guard WitnessSmt WitnessSmt.RankedReplay MemoryTrace.IntSlot

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {u : Upstream} {es : List Emission} {p : Prepared c file seed base} {k : p.Skeleton u es} {t : Nat}

def readerEntry (p : Prepared c file seed base) : State :=
  p.erased.entry base p.slot.memory p.slot.id p.slot.addr

def returnReady (value : Int) (m : Mem.Concrete.State) : State := ⟨.value (specified value),[],m⟩

/-- The plan still carries the rank of each actual request, before erasure. -/
def ReaderLinks (q : Checked p k t) (labels : Labels) (m : Mem.Concrete.State) : Prop :=
  RoutedSegmentPlan q.operations file labels p.slot.id p.slot.addr (readerEntry p) q.operations.initial
    (Carrier.rows (fixed p q.operations t)) (returnReady p.value m)

/-- The return conversion and terminal response are kept distinct from the
three memory requests and their ranked read observations. -/
structure Completed (q : Checked p k t) (labels : Labels) (m : Mem.Concrete.State) : Prop where
  reads : q.serial.reads = [(1,p.old),(4,p.value)]
  replay : RoutedReplay file labels p.slot.id p.slot.addr (readerEntry p) q.operations.initial
    (q.operations.ops (fixed p q.operations t)) (q.serial.reads.map Prod.snd) (returnReady p.value m) p.value
  run : MemoryTrace.Run file labels (readerEntry p) ["Load","Store","Load"] (definedReturn p.value m)
  slot : Mem.Concrete.InitializedInt.Holds m p.slot.id p.slot.addr p.value

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut

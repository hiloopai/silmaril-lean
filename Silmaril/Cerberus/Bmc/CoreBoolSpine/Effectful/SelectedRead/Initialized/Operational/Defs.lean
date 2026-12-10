module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational

open Core Core.Dynamics Core.MemoryTrace GlobalScalarInit

variable (p : Profile Unit)

/-- The existing partial eraser succeeds at depth three on this entire
conditional, including the arm that will not run. -/
def erased : EE := (TypedBranch.erase 3 p.source.expr).get (by rfl)

/-- Local expression entry. The parameter is already initialized in memory
when the active read is executed. -/
def entry (b : Bool) (m : Mem.Concrete.State) : State :=
  ⟨.effectExpr (erased p) (p.env b), [], m⟩

/-- The active endpoint retains the four-byte read annotation. The inactive
endpoint is the source's literal unspecified value, independent of `z`. -/
def resultAt (b : Bool) (z : Int) (m : Mem.Concrete.State) (stack : List Frame) : State :=
  if b then
    (IntSlot.Op.read.returned z p.input.base.index stack).at {m with lastUsed := some p.input.allocation}
  else
    ⟨.value (.loaded (.unspecified intTy)), stack, m⟩

def result (b : Bool) (z : Int) (m : Mem.Concrete.State) : State :=
  resultAt p b z m []

/-- Real initialized bytes at the exact parameter allocation and base.
This includes concrete alignment, lifetime, signed range and provenance facts. -/
def Slot (m : Mem.Concrete.State) : Prop :=
  Mem.Concrete.InitializedInt.Holds m p.input.allocation p.input.base.index p.input.specifiedInteger

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational

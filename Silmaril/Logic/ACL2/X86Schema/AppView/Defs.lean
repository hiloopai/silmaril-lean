module

public import Silmaril.Logic.ACL2.X86Schema.AppView.Source
public import Silmaril.Logic.ACL2.X86Run.Status.TlbThms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Schema.AppView

open Standard X86Run.Status

/-- X86ISA::APP-VIEW calls APP-VIEW$A, which calls XR on the quoted scalar key. -/
def read (persistent : Object) : Object :=
  Source.accessor.read (recordPrimitives fieldRules Tlb.recordFields) persistent

/-- Presence in the entry spine, independent of the ordered XR search and its values. -/
def hasKey (key : Object) : Object → Bool
  | .cons entry tail => decide (entry.car = key) || hasKey key tail
  | _ => false

/-- APP-VIEW defaults to T. An accepted entry for its scalar key stores NIL. -/
def projectedBit (persistent : Object) : Bool :=
  !hasKey Source.accessor.key (toRecord (recordPrimitives fieldRules Tlb.recordFields) persistent).car

/-- Agreement of the single Boolean slot and sparse entry projection. -/
def Related (foundation persistent : Object) : Prop :=
  Object.readAt X86Schema.Source.appViewPosition foundation =
    Object.ofBool (projectedBit persistent)

end Silmaril.Logic.ACL2.X86Schema.AppView

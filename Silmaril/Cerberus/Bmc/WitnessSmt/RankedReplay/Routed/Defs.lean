module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

open Core Core.Dynamics Core.MemoryTrace.IntSlot
open Mem.Concrete hiding State

/-- Each concrete link is attributed to its occurrence before erasing ranks. -/
inductive RoutedSegmentPlan {n : Nat} (c : Carrier n) (file : Program) (labels : Labels) (id addr : Int) :
    State → Int → List (Rank n) → State → Prop where
  | nil {s : State} {v : Int} : InitializedInt.Holds s.memory id addr v → RoutedSegmentPlan c file labels id addr s v [] s
  | cons {s t u : State} {v : Int} {r : Rank n} {rs : List (Rank n)} :
    InitializedInt.Holds s.memory id addr v → LinkedStep file labels id addr (c.op r) v s t →
    RoutedSegmentPlan c file labels id addr t ((c.op r).next v) rs u →
    RoutedSegmentPlan c file labels id addr s v (r :: rs) u

/-- Ordered observations from the linked witness and the final value of its
latest active write in one actual Raw trace. -/
def RoutedAgreement {n : Nat} {c : Carrier n} {x : Fixed (n+1)} (l : Linked c x)
    (file : Program) (labels : Labels) (id addr : Int) (s t : State) : Prop :=
  RoutedReplay file labels id addr s c.initial (c.ops x) (l.reads.map Prod.snd)
    t (l.writeValue (c.source (Carrier.rows x))) ∧
  Core.MemoryTrace.Run file labels s ((c.ops x).map Op.label) t ∧
  InitializedInt.Holds t.memory id addr (l.writeValue (c.source (Carrier.rows x)))

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

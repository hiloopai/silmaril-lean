module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Routed.Defs
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms

public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

open Core Core.Dynamics Core.MemoryTrace.IntSlot
open Mem.Concrete hiding State

variable {n : Nat} {c : Carrier n} {x : Fixed (n+1)} {w : Choices (n+1)}
  {file : Program} {labels : Labels} {id addr : Int} {s t : State}

theorem eraseRouted {v : Int} {rs : List (Rank n)} (h : RoutedSegmentPlan c file labels id addr s v rs t) :
    RoutedPlan file labels id addr s v (rs.map c.op) t := by
  induction h with
  | nil held => exact .nil held
  | cons held segment _ ih => exact .cons held segment ih

theorem routedAgreementProof (l : Linked c x) (pass : Passes x w)
    (p : RoutedSegmentPlan c file labels id addr s c.initial (Carrier.rows x) t) :
    RoutedReplay file labels id addr s c.initial (c.ops x) (l.reads.map Prod.snd)
      t (l.writeValue (c.source (Carrier.rows x))) ∧
    Core.MemoryTrace.Run file labels s ((c.ops x).map Op.label) t ∧
    InitializedInt.Holds t.memory id addr (l.writeValue (c.source (Carrier.rows x))) := by
  obtain ⟨replay,run,held⟩ := (eraseRouted p).replay
  have obs : readValues c.initial ((Carrier.rows x).map c.op) = l.reads.map Prod.snd := l.observations pass
  have last := l.terminalSource
  have value := (l.writeOperand last.1 last.2.1).2
  rw [obs, Carrier.finalValue_eq_payload, ← value] at replay
  rw [Carrier.finalValue_eq_payload, ← value] at held
  exact ⟨replay,run,held⟩

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

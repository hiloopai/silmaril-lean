module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

open Core.MemoryTrace.IntSlot

variable {n : Nat}

/-- Sufficient input conditions, independent of acceptance. `Linked` supplies
NA forms, the active initial rank and the actual specified scalar operands. -/
structure Serial (c : Carrier n) (x : Fixed (n+1)) extends Linked c x where
  oneThread : ∃ tid, ∀ i, i ≠ 0 → x.active i = true → (x.event i).thread = .ordinary tid
  exactPo : ∀ {a b}, x.active a = true → x.active b = true →
    x.structural .po a b = decide (a ≠ 0 ∧ b ≠ 0 ∧ a < b)
  sameSlot : ∀ {a b}, x.active a = true → x.active b = true → x.sameLoc a b = true
  noAsw : ∀ {a b}, x.active a = true → x.active b = true → x.structural .asw a b = false
  computedReads : ∀ {r}, x.active r = true → c.op r = .read →
    readValue r = finalValue c.initial ((Carrier.prefix x r).map c.op)

/-- Every selector is in range, even where the base check ignores it. The
clock is the actual rank, including at inactive ordinary events. -/
def canonical (c : Carrier n) (x : Fixed (n+1)) : Choices (n+1) :=
  ⟨fun r => c.source (Carrier.prefix x r), fun i => i.val⟩

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

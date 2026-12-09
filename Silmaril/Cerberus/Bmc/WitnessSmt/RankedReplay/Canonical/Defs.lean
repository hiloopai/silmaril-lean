module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

open Core.MemoryTrace.IntSlot

variable {n : Nat}

/-- Sufficient input conditions, independent of acceptance. `Linked` supplies
NA forms, the active initial rank and the actual specified scalar operands. -/
structure SerialStructure (c : Carrier n) (x : Fixed (n+1)) extends Linked c x where
  oneThread : ∃ tid, ∀ i, i ≠ 0 → x.active i = true → (x.event i).thread = .ordinary tid
  exactPo : ∀ {a b}, x.active a = true → x.active b = true →
    x.structural .po a b = decide (a ≠ 0 ∧ b ≠ 0 ∧ a < b)
  sameSlot : ∀ {a b}, x.active a = true → x.active b = true → x.sameLoc a b = true
  noAsw : ∀ {a b}, x.active a = true → x.active b = true → x.structural .asw a b = false

/-- The total sequential read function; only active read entries are used. -/
def prefixValue (c : Carrier n) (x : Fixed (n+1)) (r : Rank n) : Int :=
  finalValue c.initial ((Carrier.prefix x r).map c.op)

/-- Agreement of the input read operands, not a condition on choices. -/
def SerialStructure.ReadsAgree {c : Carrier n} {x : Fixed (n+1)} (h : SerialStructure c x) : Prop :=
  ∀ {r}, x.active r = true → c.op r = .read → h.readValue r = prefixValue c x r

structure Serial (c : Carrier n) (x : Fixed (n+1)) extends SerialStructure c x where
  computedReads : toSerialStructure.ReadsAgree

/-- Every selector is in range, even where the base check ignores it. The
clock is the actual rank, including at inactive ordinary events. -/
def canonical (c : Carrier n) (x : Fixed (n+1)) : Choices (n+1) :=
  ⟨fun r => c.source (Carrier.prefix x r), fun i => i.val⟩

/-- Synthesize just the specified value facts; all other fixed inputs are retained.
The integer-domain test of the unspecified-source clause is unused. -/
def withComputedValues (c : Carrier n) (x : Fixed (n+1)) : Fixed (n+1) :=
  { x with value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none,
    fun r s => decide (prefixValue c x r = c.payload s)⟩ }

/-- The synthetic sequential carrier. This is not a lowering from source. -/
def synthesize (c : Carrier n) (active : Rank n → Bool) (tid : Nat) : Fixed (n+1) :=
  withComputedValues c {
    event := fun i => ⟨if i = 0 then .initial else .ordinary tid, formOf (c.op i)⟩
    active := active
    sameLoc := fun _ _ => true
    value := ⟨fun _ => false, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩
    structural := fun rel a b => match rel with
      | .po => decide (a ≠ 0 ∧ b ≠ 0 ∧ a < b)
      | _ => false }

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

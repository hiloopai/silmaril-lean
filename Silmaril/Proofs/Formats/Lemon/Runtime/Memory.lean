module

public import Silmaril.Formats.Lemon.Runtime.Memory.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Lemon.Runtime

open Silmaril.Formats.Lemon.Runtime
open Silmaril.Formats.Lemon.Runtime.Memory

variable {C A K S R T V W O Domain : Type}
variable {machine : Machine K S R T V} {handler : Handler C A K S R T V W O}

/-- The arity check and capacity guard keep the stack in bounds across reductions. -/
theorem feed_capacity {capacity : Nat} {context : C} {extra : A} {input : Input S T}
    {before after : List (Entry K S V)} {world world' : W} {events : List (Event S R O)}
    (h : Feed machine handler capacity context extra input before world after world' events)
    (hbefore : before.length < capacity) : after.length < capacity := by
  induction h with
  | shift _ room _ => simpa using room
  | reduce _ _ room _ _ ih => exact ih (by simpa using room)
  | accept => exact Nat.lt_of_le_of_lt (Nat.zero_le _) hbefore
  | error => exact hbefore
  | overflow => exact Nat.lt_of_le_of_lt (Nat.zero_le _) hbefore

theorem trace_capacity {capacity : Nat} {inputs : List (Input S T × A)}
    {before after : Parser C A K S V} {world world' : W} {events : List (Event S R O)}
    (h : Trace machine handler capacity inputs before world after world' events)
    (hbefore : before.stack.length < capacity) : after.stack.length < capacity := by
  induction h with
  | nil => exact hbefore
  | cons push _ ih => exact ih (feed_capacity push.2.2 hbefore)

theorem slot_in_object {layout : Layout} (wellFormed : layout.WellFormed)
    (base index : Nat) (hindex : index < layout.capacity) :
    layout.slot base index + layout.entrySize ≤ base + layout.objectSize := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfields, _⟩ := wellFormed
  have hfield := (hfields layout.stack (by simp)).2
  have hmul := Nat.mul_le_mul_right layout.entrySize (Nat.succ_le_of_lt hindex)
  change layout.inlineOffset + layout.capacity * layout.entrySize ≤ layout.objectSize at hfield
  rw [Nat.succ_mul] at hmul
  calc
    layout.slot base index + layout.entrySize =
        base + (layout.inlineOffset + (index * layout.entrySize + layout.entrySize)) := by
      simp only [Layout.slot, Nat.add_assoc]
    _ ≤ base + (layout.inlineOffset + layout.capacity * layout.entrySize) :=
      Nat.add_le_add_left (Nat.add_le_add_left hmul _) _
    _ ≤ base + layout.objectSize := Nat.add_le_add_left hfield _

variable {spec : Spec C A K S R T V W O Domain}

theorem raw_excludes_live {storage : Storage Domain} {base : Address}
    {mem : Memory Domain} {parser : Parser C A K S V} {world : W}
    (raw : Raw spec.layout storage base mem) (live : spec.live storage base parser mem world) :
    False := by
  have phase := live.2.1
  rw [raw.2] at phase
  cases phase

/-- A direct Allocate/Free pair restores the byte and token footprint and uses
a release callback from the allocation's domain. Callback and destructor world
effects remain observable. -/
theorem alloc_free_restores_storage {allocate release : Callback} {domain : Domain}
    {context : C} {base : Address} {before opened after : Memory Domain}
    {world world' world'' : W} {events : List (Event S R O)}
    (alloc : spec.alloc allocate domain context before world (some base) opened world')
    (free : spec.free release (some base) opened world' after world'' events) :
    after = before ∧ spec.allocator.releases release domain := by
  obtain ⟨_, allocated, alloc, init⟩ := alloc
  obtain ⟨_, _, _, hfOwner, hfObject, hfBytes, _, frameAlloc, ownersAlloc, phasesAlloc⟩ := alloc
  obtain ⟨_, hLive, frameInit, ownersInit, phasesInit⟩ := init
  cases free with
  | heap _ finalize releaseCall =>
    obtain ⟨hLive', _, _, _, frameFinalize, ownersFinalize, phasesFinalize⟩ := finalize
    obtain ⟨_, hrelease, _, _, hOwner, hObject, hAbsent, frameFree, ownersFree, phasesFree⟩ :=
      releaseCall
    have hmatch := hLive'.1.2.2.2.2.2.1.symm.trans hLive.1.2.2.2.2.2.1
    cases Option.some.inj hmatch
    refine ⟨?_, hrelease⟩
    have bytesEq : after.bytes = before.bytes := by
      funext addr
      by_cases inside : base ≤ addr ∧ addr < base + spec.layout.objectSize
      · obtain ⟨lo, hi⟩ := inside
        have offset := Nat.sub_lt_left_of_lt_add lo hi
        have atOffset := Nat.add_sub_of_le lo
        simpa only [atOffset] using (hAbsent _ offset).trans (hfBytes _ offset).symm
      · have outside : addr < base ∨ base + spec.layout.objectSize ≤ addr := by
          by_cases lo : addr < base
          · exact Or.inl lo
          · exact Or.inr (Nat.le_of_not_gt fun hi => inside ⟨Nat.le_of_not_gt lo, hi⟩)
        rw [frameFree addr outside, frameFinalize addr outside, frameInit addr outside,
          frameAlloc addr outside]
    have ownersEq : after.owner = before.owner := by
      funext addr
      by_cases atBase : addr = base
      · subst addr
        exact hOwner.trans hfOwner.symm
      · rw [ownersFree addr atBase, ownersFinalize, ownersInit, ownersAlloc addr atBase]
    have phasesEq : after.activeObject = before.activeObject := by
      funext addr
      by_cases atBase : addr = base
      · subst addr
        exact hObject.trans hfObject.symm
      · rw [phasesFree addr atBase, phasesFinalize addr atBase, phasesInit addr atBase,
          phasesAlloc addr atBase]
    cases after
    cases before
    congr

end Silmaril.Proofs.Formats.Lemon.Runtime

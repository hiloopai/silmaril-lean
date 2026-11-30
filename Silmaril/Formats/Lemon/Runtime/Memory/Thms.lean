module

public import Silmaril.Formats.Lemon.Runtime.Memory.Defs
import Silmaril.Proofs.Formats.Lemon.Runtime.Memory

@[expose] public section

namespace Silmaril.Formats.Lemon.Runtime.Memory

variable {C A K S R T V W O Domain : Type}
variable {machine : Machine K S R T V} {handler : Handler C A K S R T V W O}

/-- A feed preserves the sentinel-inclusive capacity bound. -/
theorem _root_.Silmaril.Formats.Lemon.Runtime.Feed.preservesCapacity
    {capacity : Nat} {context : C} {extra : A} {input : Input S T}
    {before after : List (Entry K S V)} {world world' : W} {events : List (Event S R O)}
    (h : Feed machine handler capacity context extra input before world after world' events)
    (hbefore : before.length < capacity) : after.length < capacity :=
  Proofs.Formats.Lemon.Runtime.feed_capacity h hbefore

/-- Multiple consecutive feeds preserve the bound on the same object. -/
theorem _root_.Silmaril.Formats.Lemon.Runtime.Trace.preservesCapacity
    {capacity : Nat} {inputs : List (Input S T × A)}
    {before after : Parser C A K S V} {world world' : W} {events : List (Event S R O)}
    (h : Trace machine handler capacity inputs before world after world' events)
    (hbefore : before.stack.length < capacity) : after.stack.length < capacity :=
  Proofs.Formats.Lemon.Runtime.trace_capacity h hbefore

theorem Layout.slot_in_object {layout : Layout} (wellFormed : layout.WellFormed)
    (base index : Nat) (hindex : index < layout.capacity) :
    layout.slot base index + layout.entrySize ≤ base + layout.objectSize :=
  Proofs.Formats.Lemon.Runtime.slot_in_object wellFormed base index hindex

variable {spec : Spec C A K S R T V W O Domain}

/-- Raw storage, including the result of Finalize, needs Init before Feed. -/
theorem Raw.excludes_live {storage : Storage Domain} {base : Address}
    {mem : Memory Domain} {parser : Parser C A K S V} {world : W}
    (raw : Raw spec.layout storage base mem) : ¬ spec.live storage base parser mem world :=
  Proofs.Formats.Lemon.Runtime.raw_excludes_live raw

theorem Spec.alloc_free_restores_storage {allocate release : Callback} {domain : Domain}
    {context : C} {base : Address} {before opened after : Memory Domain}
    {world world' world'' : W} {events : List (Event S R O)}
    (alloc : spec.alloc allocate domain context before world (some base) opened world')
    (free : spec.free release (some base) opened world' after world'' events) :
    after = before ∧ spec.allocator.releases release domain :=
  Proofs.Formats.Lemon.Runtime.alloc_free_restores_storage alloc free

/-- The failed allocation can still have callback world effects. -/
theorem Spec.alloc_null_unchanged {callback : Callback} {domain : Domain} {context : C}
    {before after : Memory Domain} {world world' : W}
    (call : spec.alloc callback domain context before world none after world') :
    after = before := by
  obtain ⟨_, allocated, hcall, rfl⟩ := call
  exact hcall.2.2.2

end Silmaril.Formats.Lemon.Runtime.Memory

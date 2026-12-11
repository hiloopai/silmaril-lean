module

public import Silmaril.X86.ABI.Contract.Machine.Defs

public section

namespace Silmaril.Proofs.X86.ABI.Contract.Machine

open Silmaril.X86.ABI
open Silmaril.Process (Memory Byte)
open Silmaril.Machine.RegisterFragment (Sim Relator)

theorem mayCover {fine coarse : Ranges ByteRange} (h : fine.Refines coarse) (i : Nat) :
    fine.MayCover i → coarse.MayCover i := by
  cases hc : coarse.complete
  · exact fun _ => .inl hc
  · obtain ⟨hf, hsub⟩ := h.2 hc
    rintro (hh | ⟨s, hs, hi⟩)
    · simp [hf] at hh
    · exact .inr ⟨s, hsub hs, hi⟩

theorem read_eq {before after : Memory} {writes : Ranges ByteRange} {r : ByteRange}
    (frame : before.WritesWithin after writes.MayCover)
    (miss : writes.test (fun s => decide (r.Overlaps s)) = some false) :
    after.readBytes r.base r.size = before.readBytes r.base r.size := by
  obtain ⟨hc, hmiss⟩ := (Ranges.test_false _ _).mp miss
  apply frame.readBytes
  rintro j hj (hu | ⟨s, hs, hi⟩)
  · simp [hc] at hu
  · have hit := (Span.overlaps_iff r s).mpr ⟨_, (r.contains_offset j).mpr hj, hi⟩
    exact (of_decide_eq_false (hmiss s hs)) hit

theorem written {α : Type} (v : MemoryValue α) {rep : α → List Byte → Prop}
    {before after : Memory} {bs : List Byte} (len : bs.length = v.range.size)
    (h : before.writeBytes v.range.base bs = some after) (hv : v.Agrees rep bs) :
    v.Written rep before after ∧ before.WritesWithin after v.range.Contains := by
  have hp := Memory.writeBytes_permitted h
  have hb := Memory.readBacking_eq after.bytes v.range.base bs (Memory.writeBytes_get h)
  have hf := (Memory.writesOnly_iff_writesWithin _ _ _ _).mp (Memory.writeBytes_writesOnly h)
  rw [len] at hp hb hf
  exact ⟨⟨hp, bs, hb, hv⟩, hf⟩

theorem load_sound {α : Type} {v : MemoryValue α} {rep : α → List Byte → Prop}
    {decode : List Byte → Option α} (sound : ∀ bs x, decode bs = some x → rep x bs)
    {b : Memory} {r : ByteRange} (h : MemoryValue.load? decode b r = some v) :
    v.range = r ∧ v.Read rep b := by
  unfold MemoryValue.load? at h
  obtain ⟨bs, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, bs, hr, sound bs⟩

theorem output_sound {α : Type} {v : MemoryValue α} {rep : α → List Byte → Prop}
    {decode : List Byte → Option α} (sound : ∀ bs x, decode bs = some x → rep x bs)
    {b a : Memory} {r : ByteRange} (h : MemoryValue.output? decode b a r = some v) :
    v.range = r ∧ v.Written rep b a := by
  unfold MemoryValue.output? at h
  split at h
  · rename_i hw
    obtain ⟨bs, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, hw, bs, hr, sound bs⟩
  · cases h

variable {R I S T : Type} {width : R → Nat} {d : Contract I S S width}
  {c : Contract I T T width}

theorem sim (p : d.Projection c) (h : p.before = p.after) :
    Sim Relator.set d.toFrag c.toFrag Eq (fun s t => p.before s = t) := by
  intro i j heq b t hb a ha
  subst j
  subst t
  exact ⟨p.after a, p.step ha, congrFun h a⟩

end Silmaril.Proofs.X86.ABI.Contract.Machine

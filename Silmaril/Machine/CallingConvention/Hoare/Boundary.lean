module

public import Silmaril.Machine.CallingConvention.Hoare.Defs

/-! # Inspecting a translated integer ABI contract -/

public section

namespace Silmaril.Machine.CallingConvention.Hoare

open Silmaril.Logic.Hoare.Function (Representation)

variable {S R W B E : Type*} {cc : CallingConvention R} {v : View S R W B} {p : Policy S R E}
  {g : Input cc S W} {s t : S} {e : E} {q : Result cc W B ⊕ E → Prop}

theorem Entry.before_eq (h : Entry cc v p g s) : g.before = s := congrArg Input.before h.snapshot

theorem encodable_iff : (representation cc v p).encodable g ↔ Entry cc v p g g.before :=
  ⟨fun ⟨_, h⟩ => h.before_eq.symm ▸ h, fun h => ⟨g.before, h⟩⟩

/-- The exact modular condition for moving from aligned entry to
aligned caller stack, for arbitrary alignment and link size. -/
theorem caller_aligned_iff {n : Nat} (h : cc.EntryAligned n) :
    cc.CallAligned (n + cc.linkSize) ↔ (cc.entryResidue + cc.linkSize) % cc.stackAlign = 0 := by
  unfold EntryAligned at h
  unfold CallAligned
  rw [← h, Nat.mod_add_mod]

theorem normal_iff :
    (representation cc v p).accepts g q s (.inl t) ↔ Return cc v p s t ∧ q (.inl (result cc v t)) :=
  ⟨fun ⟨⟨_, ret, _⟩, k⟩ => ⟨ret, k _ ⟨ret, rfl⟩⟩,
    fun ⟨ret, yes⟩ => ⟨⟨_, ret, rfl⟩, fun _ h => h.2.symm ▸ yes⟩⟩

theorem escape_iff :
    (representation cc v p).accepts g q s (.inr e) ↔ p.escape s e ∧ q (.inr e) :=
  ⟨fun ⟨⟨_, ok, _⟩, k⟩ => ⟨ok, k _ ⟨ok, rfl⟩⟩,
    fun ⟨ok, yes⟩ => ⟨⟨_, ok, rfl⟩, fun _ h => h.2.symm ▸ yes⟩⟩

theorem wrong_pc (bad : returnPC cc v s ≠ some (v.pc t)) :
    ¬(representation cc v p).accepts g q s (.inl t) :=
  fun h => bad (normal_iff.mp h).1.control

theorem wrong_stack (bad : sp cc v t ≠ sp cc v s + cc.linkSize) :
    ¬(representation cc v p).accepts g q s (.inl t) :=
  fun h => bad (normal_iff.mp h).1.stack

theorem changed_saved {r : R} (saved : r ∈ cc.calleeSaved) (bad : v.reg t r ≠ v.reg s r) :
    ¬(representation cc v p).accepts g q s (.inl t) :=
  fun h => bad ((normal_iff.mp h).1.frame.saved r saved)

theorem changed_memory {n : Nat} (outside : ¬writable cc v p s n) (bad : v.mem t n ≠ v.mem s n) :
    ¬(representation cc v p).accepts g q s (.inl t) :=
  fun h => bad ((normal_iff.mp h).1.frame.memory n outside)

end Silmaril.Machine.CallingConvention.Hoare

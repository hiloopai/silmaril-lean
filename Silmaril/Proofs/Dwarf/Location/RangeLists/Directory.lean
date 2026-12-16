module

public import Silmaril.Dwarf.Location.RangeLists.Directory.Defs
import Silmaril.Proofs.Dwarf.Location.RangeLists.Header
import Silmaril.Proofs.Dwarf.Location.Pieces.Values

public section

namespace Silmaril.Proofs.Dwarf.Location.RangeLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.RangeLists
open Wire (Cursor)
open Pieces (bind_ok)

theorem slot_count (t : Table) (entries : Cursor) (n : Nat)
    (h : Wire.Partition entries t.offsets t.lists (n * t.format.offsetSize)) :
    slotCount t = n := by
  obtain ⟨_, pos, limit, _⟩ := h
  have width : 0 < t.format.offsetSize := by cases t.format <;> decide
  simp [slotCount, Cursor.remaining, pos, limit, width]

theorem slots_iff (t : Table) (i n : Nat) (ps : List Nat) :
    slots t i n = .ok ps ↔ Slots t i n ps := by
  constructor
  · induction n generalizing i ps with
    | zero => intro h; cases h; exact .nil i
    | succ n ih =>
      simp only [slots, bind_ok, pure, Except.pure, Except.ok.injEq, resolve_iff]
      rintro ⟨c, ⟨bounds, tag⟩, tail, ht, rfl⟩
      exact .cons bounds.1 bounds.2.1 tag (ih _ _ ht)
  · intro h
    induction h with
    | nil => rfl
    | @cons i n pos ps lo hi target _ ih =>
      let c : Cursor := ⟨t.lists.data, pos, t.lists.limit, Nat.le_of_lt hi, t.lists.bounded.2⟩
      have hc : t.resolve (slotRef t i) = .ok c :=
        (resolve_iff ..).mpr ⟨⟨lo, hi, rfl, rfl, rfl⟩, target⟩
      simp [slots, hc, ih, bind, Except.bind, pure, Except.pure, c]

private theorem inventory_iff (supplied : Option (List Nat)) (origin : Nat) (os ps : List Nat) :
    inventory supplied origin os = .ok ps ↔ Inventory supplied origin os ps := by
  cases supplied with
  | none => simp [inventory, Inventory, eq_comm]
  | some xs =>
    have eq : (os ⊆ xs ∧ xs ⊆ os) ↔ (∀ i, i ∈ os ↔ i ∈ xs) := by
      constructor
      · exact fun h i => ⟨fun hi => h.1 hi, fun hi => h.2 hi⟩
      · exact fun h => ⟨fun {_} hi => (h _).mp hi, fun {_} hi => (h _).mpr hi⟩
    simp only [inventory, Inventory, ← eq]
    split <;> grind

theorem directory_iff (s : Input) (kind : ListKind) (ref : ListRef) (d : Directory) :
    directory s kind ref = .ok d ↔ Declared s kind ref d := by
  cases hv : s.ctx.version with
  | v4 =>
    cases ref with
    | indexed => simp [directory, Declared, hv]
    | direct off =>
      simp only [directory, Declared, hv]
      split
      · grind
      split
      · grind
      simp only [bind_ok, seek_iff, inventory_iff, pure, Except.pure, Except.ok.injEq]
      cases d; simp; grind
  | v5 =>
    simp only [directory, Declared, hv, bind_ok, Prod.exists, header_iff]
    constructor
    · rintro ⟨t, next, hdr, h⟩
      split at h
      · cases h
      split at h
      · cases h
      simp only [bind_ok, resolve_iff, slots_iff, inventory_iff, pure, Except.pure,
        Except.ok.injEq] at h
      obtain ⟨c, ⟨bounds, target⟩, os, slots, ps, starts, rfl⟩ := h
      exact ⟨t, next, os, hdr, by grind, rfl, bounds, target, by omega, slots, starts⟩
    · rintro ⟨t, next, os, hdr, fmt, payload, bounds, target, le, slot, starts⟩
      refine ⟨t, next, hdr, ?_⟩
      simp only [ite_eq_right (show ¬ t.format ≠ s.format by grind),
        ite_eq_right (show ¬ slotCount t > maxStarts by omega),
        bind_ok, resolve_iff, slots_iff, inventory_iff, pure, Except.pure, Except.ok.injEq]
      exact ⟨d.target, ⟨bounds, target⟩, os, slot, d.starts, starts, by rw [← payload]⟩

end Silmaril.Proofs.Dwarf.Location.RangeLists

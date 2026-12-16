module

public import Silmaril.Dwarf.Location.RangeLists.Header.Defs
import Silmaril.Proofs.Dwarf.Location.ByteLists.Entries
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Location.Sections

public section

namespace Silmaril.Proofs.Dwarf.Location.RangeLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.RangeLists
open Wire (Cursor)
open ByteLists (seq_ok fixed_ok pure_ok field_ok)

theorem seek_iff (origin c : Cursor) (pos : Nat) :
    seek origin pos = .ok c ↔ At origin pos c := by
  unfold seek At
  cases c
  split <;> simp_all <;> grind

theorem test_ok {α : Type} (p : Prop) [Decidable p] (a b : DecodeM α)
    (c : Cursor) (out : α × Cursor) :
    (if p then a else b) c = .ok out ↔ (p ∧ a c = .ok out) ∨ (¬p ∧ b c = .ok out) := by
  split <;> simp_all

theorem thrown {α : Type} (err : DecodeError) (c : Cursor) (out : α × Cursor) :
    (throw err : DecodeM α) c ≠ .ok out := by intro h; cases h

private theorem preamble (ctx : Context) (body count : Cursor) :
    checkHeader ctx body = .ok ((), count) ↔ Preamble ctx body count := by
  unfold checkHeader
  simp [seq_ok, fixed_ok, test_ok, thrown, pure_ok, Preamble]
  grind

theorem lift_ok {α : Type} (m : Except DecodeError α) (c r : Cursor) (x : α) :
    (liftM m : DecodeM α) c = .ok (x, r) ↔ m = .ok x ∧ c = r := by
  cases m with
  | error => constructor <;> intro h; cases h; cases h.1
  | ok y => change Except.ok (y, c) = Except.ok (x, r) ↔ _; simp

theorem header_iff (ctx : Context) (kind : ListKind) (src : Cursor) (t : Table) (next : Cursor) :
    readTable ctx kind src = .ok (t, next) ↔ Header ctx kind src t next := by
  simp only [readTable, seq_ok, field_ok, pure_ok, lift_ok, fixed_ok, Wire.contribution_iff,
    Wire.take_iff, Header, Prod.exists]
  constructor
  · rintro ⟨fmt, body, rest, ⟨mid, len, part⟩, os, ls, rest', ⟨hdr, rfl⟩, rfl, rfl⟩
    obtain ⟨_, c, hp, n, e, hn, split⟩ := hdr
    exact ⟨rfl, rfl, mid, body, c, e, n, len, part, (preamble ..).mp hp, hn, split⟩
  · rintro ⟨rfl, rfl, mid, body, c, e, n, len, part, hp, hn, split⟩
    exact ⟨t.format, body, next, ⟨mid, len, part⟩, t.offsets, t.lists, next,
      ⟨⟨(), c, (preamble ..).mpr hp, n, e, hn, split⟩, rfl⟩, rfl, rfl⟩

theorem resolve_iff (t : Table) (ref : ListRef) (c : Cursor) :
    t.resolve ref = .ok c ↔ At t.lists c.pos c ∧ t.Targets ref c.pos := by
  constructor
  · intro h
    obtain ⟨data, limit, lo, hi, target⟩ := resolve_spec _ _ _ h
    exact ⟨⟨lo, hi, data, limit, rfl⟩, target⟩
  · rintro ⟨payload, target⟩
    have hit := (seek_iff ..).mpr payload
    cases ref with
    | direct =>
      obtain ⟨kind, pos⟩ := target
      simpa [Table.resolve, kind, ← pos] using hit
    | indexed base i =>
      obtain ⟨kind, hb, slot, delta, rest, hd, hl, hp, field, pos⟩ := target
      have positive : 0 < t.format.offsetSize := by cases t.format <;> decide
      have cursor : At t.offsets (base.value + i * t.format.offsetSize) slot := by
        obtain ⟨_, ⟨_, _, _, _, hr, endPos⟩, _⟩ := field
        have := rest.bounded
        exact ⟨by omega, by omega, hd, hl, hp⟩
      have read := (fixed_ok ..).mpr field
      have here := (seek_iff ..).mpr cursor
      rw [hb] at here pos
      simpa [Table.resolve, kind, hb, here, read, bind, Except.bind, ← pos] using hit

end Silmaril.Proofs.Dwarf.Location.RangeLists

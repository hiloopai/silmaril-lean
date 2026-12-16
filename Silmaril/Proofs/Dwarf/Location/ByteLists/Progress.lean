module

public import Silmaril.Dwarf.Location.ByteLists.Grammar.Defs

public section

namespace Silmaril.Proofs.Dwarf.Location.ByteLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.ByteLists
open Wire (Cursor)

private def Forward (c r : Cursor) : Prop :=
  r.data = c.data ∧ r.limit = c.limit ∧ c.pos ≤ r.pos

private theorem fixed_moves (c r : Cursor) (n x : Nat) (h : fixedDigits n c x r) :
    Forward c r ∧ r.pos = c.pos + n := by
  obtain ⟨_, ⟨_, _, _, hd, hl, hp⟩, _⟩ := h
  exact ⟨⟨hd, hl, by omega⟩, hp⟩

private theorem leb_moves (c r : Cursor) (x : Nat) (h : lebDigits c x r) : Forward c r := by
  obtain ⟨_, _, ⟨_, _, hd, hl, hp⟩, _⟩ := h
  exact ⟨hd, hl, by omega⟩

private theorem slice_moves (c b r : Cursor) (n : Nat) (h : Wire.Partition c b r n) :
    Forward c r := by
  obtain ⟨_, _, _, hd, hl, hp⟩ := h
  exact ⟨hd, hl, by omega⟩

private theorem operands_move (s : Size) (c r : Cursor) (row : Record) (tag : Nat)
    (h : Operands s c row r tag) : Forward c r := by
  unfold Operands at h
  split at h <;>
    grind [BaseField, BoundedFields, Counted, → fixed_moves, → leb_moves, → slice_moves, Forward]

theorem record_moves (v : Version) (s : Size) (c r : Cursor) (row : Record)
    (h : RecordBytes v s c row r) :
    r.data = c.data ∧ r.limit = c.limit ∧ c.pos < r.pos := by
  have pos : 0 < s.bytes := by cases s <;> decide
  cases v with
  | v4 =>
    obtain ⟨a, m, b, k, ha, hb, body⟩ := h
    grind [Legacy, Counted, → fixed_moves, → slice_moves, Forward]
  | v5 =>
    obtain ⟨tag, m, ht, body⟩ := h
    have := operands_move s m r row tag body
    grind [→ fixed_moves, Forward]

theorem encoded_moves (v : Version) (s : Size) (c r : Cursor) (ls : RawList)
    (h : Encoded v s c ls r) :
    r.data = c.data ∧ r.limit = c.limit ∧ c.pos < r.pos := by
  induction h <;> grind [→ record_moves]

end Silmaril.Proofs.Dwarf.Location.ByteLists

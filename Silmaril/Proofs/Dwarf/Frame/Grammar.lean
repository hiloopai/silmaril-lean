module

public import Silmaril.Dwarf.Frame.Grammar.Defs
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Frame.Grammar

open Silmaril.Dwarf Silmaril.Dwarf.Frame.Grammar

theorem field_ok {α β ε : Type} (err : Nat → Wire.Error → ε) (r : Wire.Reader β)
    (k : β → Wire.Cursor → Except ε α) (c : Wire.Cursor) (x : α) :
    field err r k c = .ok x ↔ ∃ v mid, r c = .ok (v, mid) ∧ k v mid = .ok x := by
  unfold field
  cases r c with
  | error _ => simp
  | ok pair =>
    obtain ⟨a, b⟩ := pair
    simp [and_assoc]

theorem pattern_ok {α ε : Type} (err : Nat → Wire.Error → ε) (e : Wire.Endian)
    (p : Pattern α) (c : Wire.Cursor) (v : α) (rest : Wire.Cursor) :
    p.read err e c = .ok (v, rest) ↔ p.Matches e c v rest := by
  induction p generalizing c with
  | result _ => simp [Pattern.read, Pattern.Matches, eq_comm]
  | fixed _ _ ih => simp only [Pattern.read, field_ok, Wire.uint_iff, ih, Pattern.Matches]
  | bytes _ _ ih => simp only [Pattern.read, field_ok, Wire.take_iff, ih, Pattern.Matches]
  | unsigned _ ih =>
    simp only [Pattern.read, field_ok, Wire.uleb_iff, ih, Pattern.Matches]
    constructor
    · rintro ⟨_, mid, ⟨lt, d, hd, rfl⟩, tail⟩
      exact ⟨d, mid, hd, lt, tail⟩
    · rintro ⟨d, mid, hd, lt, tail⟩
      exact ⟨d.unsigned, mid, ⟨lt, d, hd, rfl⟩, tail⟩
  | signed _ ih =>
    simp only [Pattern.read, field_ok, Wire.sleb_iff, ih, Pattern.Matches]
    constructor
    · rintro ⟨_, mid, ⟨lo, hi, d, hd, rfl⟩, tail⟩
      exact ⟨d, mid, hd, lo, hi, tail⟩
    · rintro ⟨d, mid, hd, lo, hi, tail⟩
      exact ⟨d.signed, mid, ⟨lo, hi, d, hd, rfl⟩, tail⟩

private theorem advanced_add {a b c : Wire.Cursor} {n k : Nat}
    (h : Wire.Advanced a b n) (t : Wire.Advanced b c k) :
    Wire.Advanced a c (n + k) :=
  ⟨t.1.trans h.1, t.2.1.trans h.2.1, by rw [t.2.2, h.2.2, Nat.add_assoc]⟩

theorem pattern_span {α : Type} {e : Wire.Endian} {p : Pattern α}
    {c rest : Wire.Cursor} {v : α} (h : p.Matches e c v rest) :
    ∃ n, Wire.Advanced c rest n := by
  induction p generalizing c with
  | result _ =>
    obtain ⟨_, rfl⟩ := h
    exact ⟨0, rfl, rfl, rfl⟩
  | fixed n _ ih =>
    obtain ⟨x, _, ⟨_, part, _⟩, tail⟩ := h
    obtain ⟨k, ht⟩ := ih x tail
    exact ⟨n + k, advanced_add part.2.2.2 ht⟩
  | bytes n _ ih =>
    obtain ⟨s, _, part, tail⟩ := h
    obtain ⟨k, ht⟩ := ih s.bytes tail
    exact ⟨n + k, advanced_add part.2.2.2 ht⟩
  | unsigned _ ih =>
    obtain ⟨d, _, span, _, tail⟩ := h
    obtain ⟨k, ht⟩ := ih d.unsigned tail
    exact ⟨d.size + k, advanced_add span.2.2 ht⟩
  | signed _ ih =>
    obtain ⟨d, _, span, _, _, tail⟩ := h
    obtain ⟨k, ht⟩ := ih d.signed tail
    exact ⟨d.size + k, advanced_add span.2.2 ht⟩

theorem encodes_span {e : Wire.Endian} {w : Frame.Width} {f : Int}
    {c rest : Wire.Cursor} {op : Frame.Instr} (h : Encodes e w f c op rest) :
    ∃ n, Wire.Advanced c rest (1 + n) := by
  obtain ⟨_, _, _, ⟨_, part, _⟩, _, tail⟩ := h
  obtain ⟨n, ht⟩ := pattern_span tail
  exact ⟨n, advanced_add part.2.2.2 ht⟩

end Silmaril.Proofs.Dwarf.Frame.Grammar

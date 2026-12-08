module

public import Silmaril.Formats.Compression.Zstd.Huffman.SingleStream.Defs
import Init.Omega

public section

/-! Determinacy of Huffman stream decoding over the canonical layout. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Unique

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.Huffman.SingleStream
open Silmaril.Formats.Compression.Zstd.Huffman.Weights (slots)

/-! ## Bits -/

theorem value_append (f g : List Bit) :
    Bit.bitsToNatMSB (f ++ g) = Bit.bitsToNatMSB f * 2 ^ g.length + Bit.bitsToNatMSB g := by
  induction f with
  | nil => simp [Bit.bitsToNatMSB]
  | cons b f ih =>
    simp only [List.cons_append, Bit.bitsToNatMSB, List.length_append, ih, Nat.pow_add]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem value_lt (f : List Bit) : Bit.bitsToNatMSB f < 2 ^ f.length := by
  induction f with
  | nil => simp [Bit.bitsToNatMSB]
  | cons b f ih =>
    simp only [Bit.bitsToNatMSB, List.length_cons, Nat.pow_succ]
    have : Bit.toNat b ≤ 1 := by unfold Bit.toNat; split <;> omega
    have : Bit.toNat b * 2 ^ f.length ≤ 2 ^ f.length := by
      calc Bit.toNat b * 2 ^ f.length ≤ 1 * 2 ^ f.length := Nat.mul_le_mul_right _ this
        _ = 2 ^ f.length := Nat.one_mul _
    omega

/-! ## The canonical layout -/

/-- Code widths are positive and at most the depth, and two entries whose
left-aligned slot intervals share a point are the same entry. -/
structure Canonical (depth : Nat) (entries : List Entry) : Prop where
  widths : ∀ entry ∈ entries, 1 ≤ entry.width ∧ entry.width ≤ depth
  disjoint : ∀ entry ∈ entries, ∀ entry' ∈ entries, ∀ point,
    entry.start depth ≤ point → point < entry.finish depth →
    entry'.start depth ≤ point → point < entry'.finish depth → entry = entry'

theorem head_interval {depth start weight symbol : Nat} (positive : 0 < weight)
    (bounded : weight ≤ depth) (aligned : start % slots weight = 0) :
    let entry : Entry := ⟨symbol, depth + 1 - weight, start / slots weight⟩
    entry.start depth = start ∧ entry.finish depth = start + slots weight := by
  have span : depth - (depth + 1 - weight) = weight - 1 := by omega
  have slotsEq : slots weight = 2 ^ (weight - 1) := by
    simp [slots, show weight ≠ 0 by omega]
  have startEq : start / slots weight * 2 ^ (weight - 1) = start := by
    rw [← slotsEq]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)
  simp only [Entry.start, Entry.finish, Entry.span, span]
  exact ⟨startEq, by rw [startEq, slotsEq]⟩

theorem layout_facts {depth : Nat} :
    ∀ {start finish : Nat} {rank : List (Nat × Nat)} {entries : List Entry},
      LayoutWire depth start rank entries finish →
      (∀ entry ∈ entries, 1 ≤ entry.width ∧ entry.width ≤ depth ∧ start ≤ entry.start depth) ∧
        ∀ entry ∈ entries, ∀ entry' ∈ entries, ∀ point,
          entry.start depth ≤ point → point < entry.finish depth →
          entry'.start depth ≤ point → point < entry'.finish depth → entry = entry'
  | _, _, _, _, .done _ => ⟨by simp, by simp⟩
  | start, _, _, _, .code (weight := weight) positive bounded _ aligned _ rest => by
    obtain ⟨facts, disjoint⟩ := layout_facts rest
    have hs : ∀ symbol, (⟨symbol, depth + 1 - weight, start / slots weight⟩ : Entry).start depth =
        start := fun symbol => (head_interval (symbol := symbol) positive bounded aligned).1
    have hf : ∀ symbol, (⟨symbol, depth + 1 - weight, start / slots weight⟩ : Entry).finish depth =
        start + slots weight :=
      fun symbol => (head_interval (symbol := symbol) positive bounded aligned).2
    refine ⟨?_, ?_⟩
    · intro entry member
      rcases List.mem_cons.mp member with rfl | inRest
      · exact ⟨by simp; omega, by simp; omega, by rw [hs]; exact Nat.le_refl _⟩
      · obtain ⟨w1, w2, after⟩ := facts entry inRest
        exact ⟨w1, w2, by omega⟩
    · intro entry member entry' member' point lo hi lo' hi'
      rcases List.mem_cons.mp member with rfl | inRest <;>
        rcases List.mem_cons.mp member' with rfl | inRest'
      · rfl
      · rw [hf] at hi; have := (facts entry' inRest').2.2; omega
      · rw [hf] at hi'; have := (facts entry inRest).2.2; omega
      · exact disjoint entry inRest entry' inRest' point lo hi lo' hi'

theorem canonical_of_table {tree : Huffman.Weights.Tree} {table : Table}
    (wire : TableWire tree table) :
    Canonical tree.depth table.entries := by
  obtain ⟨facts, disjoint⟩ := layout_facts wire.2
  exact ⟨fun entry member => ⟨(facts entry member).1, (facts entry member).2.1⟩, disjoint⟩

/-! ## Prefix-freeness and stream decoding -/

/-- If one entry's code is a prefix of another's field in the same bit
string, the second entry's interval starts inside the first's, so the two
entries are equal. -/
theorem prefix_entry {depth : Nat} {entries : List Entry} (canonical : Canonical depth entries)
    {entry entry' : Entry} (member : entry ∈ entries) (member' : entry' ∈ entries)
    {field field' tail tail' : List Bit} (length : field.length = entry.width)
    (value : Bit.bitsToNatMSB field = entry.code) (length' : field'.length = entry'.width)
    (value' : Bit.bitsToNatMSB field' = entry'.code) (same : field ++ tail = field' ++ tail')
    (shorter : entry.width ≤ entry'.width) : entry = entry' := by
  have bound' := (canonical.widths entry' member').2
  obtain ⟨extra, hExtra⟩ : ∃ extra, extra = tail.take (entry'.width - entry.width) := ⟨_, rfl⟩
  have split : field' = field ++ extra := by
    have h : field' = (field' ++ tail').take field'.length := by simp
    rw [h, ← same, List.take_append, List.take_of_length_le (by omega), length,
      length', hExtra]
  have extraLength : extra.length = entry'.width - entry.width := by
    have := congrArg List.length split
    simp only [List.length_append] at this; omega
  have code' : entry'.code = entry.code * 2 ^ extra.length + Bit.bitsToNatMSB extra := by
    rw [← value', split, value_append, value]
  have spanSplit : entry.span depth = 2 ^ extra.length * entry'.span depth := by
    simp only [Entry.span, ← Nat.pow_add, extraLength]; congr 1; omega
  have small : Bit.bitsToNatMSB extra * entry'.span depth < 2 ^ extra.length * entry'.span depth :=
    Nat.mul_lt_mul_of_pos_right (value_lt extra) (Nat.pow_pos (by decide : 0 < 2))
  have startEq : entry'.start depth =
      entry.start depth + Bit.bitsToNatMSB extra * entry'.span depth := by
    simp only [Entry.start, code', spanSplit, Nat.add_mul, Nat.mul_assoc]
  have finishEq :
      entry.finish depth = entry.start depth + 2 ^ extra.length * entry'.span depth := by
    simp only [Entry.finish, spanSplit]
  have positive : 0 < entry'.span depth := Nat.pow_pos (by decide : 0 < 2)
  exact canonical.disjoint entry member entry' member' (entry'.start depth) (by omega) (by omega)
    (Nat.le_refl _) (by simp only [Entry.finish]; omega)

theorem prefix_step {depth : Nat} {entries : List Entry} (canonical : Canonical depth entries)
    {entry entry' : Entry} (member : entry ∈ entries) (member' : entry' ∈ entries)
    {field field' tail tail' : List Bit} (length : field.length = entry.width)
    (value : Bit.bitsToNatMSB field = entry.code) (length' : field'.length = entry'.width)
    (value' : Bit.bitsToNatMSB field' = entry'.code) (same : field ++ tail = field' ++ tail') :
    entry = entry' ∧ tail = tail' := by
  have entries_eq : entry = entry' := by
    rcases Nat.le_total entry.width entry'.width with h | h
    · exact prefix_entry canonical member member' length value length' value' same h
    · exact (prefix_entry canonical member' member length' value' length value same.symm h).symm
  subst entries_eq
  exact ⟨rfl, (List.append_inj same (length.trans length'.symm)).2⟩

theorem stream_cases {entries : List Entry} {bits : List Bit} {out : List UInt8}
    (wire : StreamWire entries bits out) :
    (bits = [] ∧ out = []) ∨ ∃ entry field tail bytes, entry ∈ entries ∧
      field.length = entry.width ∧ Bit.bitsToNatMSB field = entry.code ∧
      StreamWire entries tail bytes ∧ bits = field ++ tail ∧
      out = entry.symbol.toUInt8 :: bytes := by
  cases wire with
  | done => exact .inl ⟨rfl, rfl⟩
  | symbol member length value rest =>
    exact .inr ⟨_, _, _, _, member, length, value, rest, rfl, rfl⟩

theorem stream_unique_bounded {depth : Nat} {entries : List Entry}
    (canonical : Canonical depth entries) :
    ∀ (n : Nat) {bits : List Bit} {out out' : List UInt8}, bits.length ≤ n →
      StreamWire entries bits out → StreamWire entries bits out' → out = out'
  | n, bits, out, out', bound, wire, wire' => by
    rcases stream_cases wire with ⟨rfl, rfl⟩ |
        ⟨entry, field, tail, bytes, member, length, value, rest, rfl, rfl⟩ <;>
      rcases stream_cases wire' with ⟨same, rfl⟩ |
        ⟨entry', field', tail', bytes', member', length', value', rest', same, rfl⟩
    · rfl
    · have := (canonical.widths _ member').1
      have := congrArg List.length same
      simp only [List.length_append, List.length_nil] at this; omega
    · have := (canonical.widths _ member).1
      have := congrArg List.length same
      simp only [List.length_append, List.length_nil] at this; omega
    · obtain ⟨rfl, rfl⟩ := prefix_step canonical member member' length value length' value' same
      have := (canonical.widths _ member).1
      match n with
      | 0 => simp only [List.length_append] at bound; omega
      | n + 1 =>
        rw [stream_unique_bounded canonical n
          (by simp only [List.length_append] at bound; omega) rest rest']

/-- Over a canonical layout, a bit string decodes to at most one symbol
sequence. -/
theorem stream_unique {depth : Nat} {entries : List Entry} (canonical : Canonical depth entries)
    {bits : List Bit} {out out' : List UInt8}
    (wire : StreamWire entries bits out) (wire' : StreamWire entries bits out') : out = out' :=
  stream_unique_bounded canonical bits.length (Nat.le_refl _) wire wire'

end Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Unique

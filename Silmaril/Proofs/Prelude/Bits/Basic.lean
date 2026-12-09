module

public import Silmaril.Prelude.Bits.Defs
public import Silmaril.Proofs.Prelude.Bits.Packed
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Bits.Thms`: the operations on kernel bits against `toList`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.Bits

open Silmaril Silmaril.KBits Silmaril.KBits.Packed

/-! ## Lists -/

theorem getD_append {l r : List Bool} {k : Nat} :
    (l ++ r).getD k false = if k < l.length then l.getD k false else r.getD (k - l.length) false := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega)]

theorem map_getD_eq {L : List Bool} {off w : Nat} (h : off + w ≤ L.length) :
    (List.range w).map (fun i => L.getD (off + i) false) = (L.drop off).take w := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show off + i < L.length by omega)]

theorem take_drop_append {l r : List Bool} {off w : Nat} :
    ((l ++ r).drop off).take w =
      if off + w ≤ l.length then (l.drop off).take w
      else if l.length ≤ off then (r.drop (off - l.length)).take w
      else l.drop off ++ (r.drop 0).take (w - (l.length - off)) := by
  split
  · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · split
    · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    · rw [List.drop_append_of_le_length (by omega), List.take_append, List.take_of_length_le
        (by simp; omega)]
      simp only [List.length_drop, List.drop_zero]

theorem length_packed_toList (w v : Nat) : (Packed.toList w v).length = w := by
  simp [Packed.toList]

theorem getD_packed_toList {w v i : Nat} (h : i < w) : (Packed.toList w v).getD i false = pbit v i := by
  simp [Packed.toList, List.getD_eq_getElem?_getD, h]

/-! ## Lengths -/

theorem wf_node {n : Nat} {l r : KBits} :
    (KBits.node n l r).wf = true ↔ n = l.len + r.len ∧ l.wf = true ∧ r.wf = true := by
  simp [KBits.wf, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem length_toList : ∀ t : KBits, t.wf = true → t.toList.length = t.len
  | .leaf n v, _ => length_packed_toList n v
  | .node n l r, h => by
    obtain ⟨hn, hl, hr⟩ := wf_node.1 h
    simp [KBits.toList, KBits.len, length_toList l hl, length_toList r hr, hn]

/-! ## Reads -/

theorem read_repr : ∀ (t : KBits) (off w : Nat), t.wf = true → off + w ≤ t.len →
    Repr w (fun i => t.toList.getD (off + i) false) (t.read off w)
  | .leaf n v, off, w, _, h => by
    simp only [KBits.len] at h
    exact repr_congr (repr_window v off w) fun i hi => by
      simp only [KBits.toList]; rw [getD_packed_toList (by omega)]
  | .node n l r, off, w, hw, h => by
    obtain ⟨hn, hl, hr⟩ := wf_node.1 hw
    simp only [KBits.len] at h
    have hll := length_toList l hl
    simp only [KBits.read]
    split
    · exact repr_congr (read_repr l off w hl (by omega)) fun i hi => by
        simp only [KBits.toList, getD_append, hll, show off + i < l.len by omega, ite_true]
    · split
      · exact repr_congr (read_repr r _ w hr (by omega)) fun i hi => by
          simp only [KBits.toList, getD_append, hll, show ¬ off + i < l.len by omega, ite_false]
          congr 1; omega
      · have h1 := read_repr l off (l.len - off) hl (by omega)
        have h2 := read_repr r 0 (w - (l.len - off)) hr (by omega)
        have hc := repr_cat h1 h2
        rw [show l.len - off + (w - (l.len - off)) = w by omega] at hc
        refine repr_congr hc fun i hi => ?_
        simp only [KBits.toList, getD_append, hll]
        split
        · simp [show off + i < l.len by omega]
        · simp only [show ¬ off + i < l.len by omega, ite_false]
          congr 1; omega

theorem toList_read (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    Packed.toList w (t.read off w) = (t.toList.drop off).take w := by
  rw [toList_of_repr (read_repr t off w ht h), map_getD_eq (by rw [length_toList t ht]; exact h)]

/-! ## Slices -/

theorem len_slice : ∀ (t : KBits) (off w : Nat), (t.slice off w).len = w
  | .leaf _ _, _, _ => rfl
  | .node _ l r, off, w => by
    simp only [KBits.slice]
    split
    · exact len_slice l off w
    · split
      · exact len_slice r _ w
      · rfl

theorem slice_spec : ∀ (t : KBits) (off w : Nat), t.wf = true → off + w ≤ t.len →
    (t.slice off w).wf = true ∧ (t.slice off w).toList = (t.toList.drop off).take w
  | .leaf n v, off, w, _, h => by
    simp only [KBits.len] at h
    refine ⟨rfl, ?_⟩
    simp only [KBits.slice, KBits.toList]
    rw [toList_of_repr (repr_window v off w)]
    have := map_getD_eq (L := Packed.toList n v) (off := off) (w := w)
      (by rw [length_packed_toList]; exact h)
    rw [← this]
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    rw [getD_packed_toList (by omega)]
  | .node n l r, off, w, hw, h => by
    obtain ⟨hn, hl, hr⟩ := wf_node.1 hw
    simp only [KBits.len] at h
    have hll := length_toList l hl
    simp only [KBits.slice, KBits.toList, take_drop_append, hll]
    split
    · exact slice_spec l off w hl (by omega)
    · split
      · exact slice_spec r _ w hr (by omega)
      · obtain ⟨h1, h2⟩ := slice_spec l off (l.len - off) hl (by omega)
        obtain ⟨h3, h4⟩ := slice_spec r 0 (w - (l.len - off)) hr (by omega)
        refine ⟨wf_node.2 ⟨by rw [len_slice, len_slice]; omega, h1, h3⟩, ?_⟩
        rw [KBits.toList, h2, h4, List.take_of_length_le (by simp; omega)]

/-! ## Canonical equality -/

theorem toList_eq_iff_read_eq {a b : KBits} (ha : a.wf = true) (hb : b.wf = true) :
    a.toList = b.toList ↔ a.len = b.len ∧ a.read 0 a.len = b.read 0 b.len := by
  constructor
  · intro h
    have hlen : a.len = b.len := by rw [← length_toList a ha, ← length_toList b hb, h]
    refine ⟨hlen, ?_⟩
    have hb' := read_repr b 0 b.len hb (by omega)
    rw [← hlen] at hb' ⊢
    exact repr_unique (read_repr a 0 a.len ha (by omega)) hb' fun i _ => by rw [h]
  · rintro ⟨hlen, hr⟩
    have e1 := toList_read a 0 a.len ha (by omega)
    have e2 := toList_read b 0 b.len hb (by omega)
    rw [List.drop_zero, List.take_of_length_le (by rw [length_toList a ha]; exact Nat.le_refl _)] at e1
    rw [List.drop_zero, List.take_of_length_le (by rw [length_toList b hb]; exact Nat.le_refl _)] at e2
    rw [← e1, ← e2, hr, hlen]

theorem toList_kofList (bs : List Bool) : (KBits.ofList bs).toList = bs :=
  Proofs.Prelude.Bits.toList_ofList bs

/-! ## Kernel bytes -/

theorem pbit_div256 (v i : Nat) : pbit v (8 + i) = pbit (v / 256) i := by
  simp only [pbit]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow]
  congr 1; unfold pos; omega

theorem pbit_mod256 (v i : Nat) (h : i < 8) : pbit (v % 256) i = pbit v i := by
  simp only [pbit]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  simp [show pos i < 8 by unfold pos; omega]

theorem packed_toList_unpack : ∀ (n v : Nat),
    Packed.toList (8 * n) v = (KBytes.unpack n v).flatMap octetBits
  | 0, _ => rfl
  | n + 1, v => by
    simp only [KBytes.unpack, List.flatMap_cons, ← packed_toList_unpack n (v / 256)]
    simp only [Packed.toList, show 8 * (n + 1) = 8 + 8 * n by omega, List.range_add,
      List.map_append, List.map_map]
    congr 1
    · simp only [octetBits, Packed.toList, UInt8.toNat_ofNat']
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      rw [show (2 : Nat) ^ 8 = 256 from rfl, pbit_mod256 v i hi]
    · apply List.map_congr_left
      intro i _
      exact pbit_div256 v i

theorem len_ofKBytes : ∀ t : KBytes, (ofKBytes t).len = 8 * t.len
  | .leaf _ _ => rfl
  | .node _ _ _ => rfl

theorem toList_ofKBytes : ∀ t : KBytes, (ofKBytes t).toList = t.toList.flatMap octetBits
  | .leaf n v => packed_toList_unpack n v
  | .node _ l r => by
    simp [ofKBytes, KBits.toList, KBytes.toList, toList_ofKBytes l, toList_ofKBytes r]

theorem wf_ofKBytes : ∀ t : KBytes, (ofKBytes t).wf = t.wf
  | .leaf _ _ => rfl
  | .node n l r => by
    simp only [ofKBytes, KBits.wf, len_ofKBytes, wf_ofKBytes l, wf_ofKBytes r, KBytes.wf]
    have : (8 * n == 8 * l.len + 8 * r.len) = (n == l.len + r.len) := by
      apply Bool.eq_iff_iff.2; simp only [beq_iff_eq]; omega
    rw [this]

/-! ## Padding -/

theorem packed_toList_pad {w k : Nat} {f : Nat → Bool} {x : Nat} (hx : Repr w f x)
    (hk : w ≤ 8 * k) :
    Packed.toList (8 * k) x = (List.range w).map f ++ List.replicate (8 * k - w) false := by
  apply List.ext_getElem (by simp [Packed.toList]; omega)
  intro i h1 h2
  simp only [Packed.toList, List.getElem_map, List.getElem_range, pbit_of_repr hx]
  rw [List.getElem_append]
  split
  · rename_i h; simp only [List.length_map, List.length_range] at h; simp [h]
  · rename_i h; simp only [List.length_map, List.length_range] at h; simp [h]

theorem bytes_window (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    (t.window off w).bytes.toList.flatMap octetBits =
      (t.toList.drop off).take w ++ List.replicate (8 * octets w - w) false := by
  simp only [KBits.window, KBytes.toList, ← packed_toList_unpack]
  rw [packed_toList_pad (read_repr t off w ht h) (by unfold octets; omega),
    map_getD_eq (by rw [length_toList t ht]; exact h)]

theorem toList_padded_toKBits (p : Padded) (hp : p.bytes.wf = true)
    (hl : p.bitLen ≤ 8 * p.bytes.len) :
    p.toKBits.toList = (p.bytes.toList.flatMap octetBits).take p.bitLen := by
  have := (slice_spec (ofKBytes p.bytes) 0 p.bitLen (by rw [wf_ofKBytes]; exact hp)
    (by rw [len_ofKBytes]; omega)).2
  rw [Padded.toKBits, this, toList_ofKBytes, List.drop_zero]

theorem window_toKBits (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    (t.window off w).toKBits.toList = (t.toList.drop off).take w := by
  rw [toList_padded_toKBits _ rfl (by simp [KBits.window, KBytes.len, octets]; omega),
    bytes_window t off w ht h]
  simp only [KBits.window]
  rw [List.take_append_of_le_length (by simp; rw [length_toList t ht]; omega),
    List.take_of_length_le (by simp; rw [length_toList t ht]; omega)]

theorem window_valid (t : KBits) (off w : Nat) (ht : t.wf = true) (h : off + w ≤ t.len) :
    (t.window off w).valid = true := by
  have hr := read_repr t off w ht h
  have hlt := lt_of_repr hr
  simp only [Padded.valid, KBits.window, KBytes.wf, KBytes.len, KBytes.read, Nat.mul_zero,
    Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt, beq_self_eq_true, Bool.true_and, beq_iff_eq]
  exact repr_unique (repr_window _ 0 w) (canonical_of_repr hr) fun i _ => by simp

/-! ## Aligned bytes -/

theorem toKBytesAligned_spec : ∀ t : KBits, t.wf = true → t.len % 8 = 0 →
    t.toKBytesAligned.wf = true ∧ t.toKBytesAligned.len = t.len / 8 ∧
      t.toKBytesAligned.toList.flatMap octetBits = t.toList
  | .leaf n v, _, h => by
    simp only [KBits.len] at h
    refine ⟨rfl, rfl, ?_⟩
    simp only [toKBytesAligned, KBytes.toList, KBits.toList, ← packed_toList_unpack]
    congr 1; omega
  | .node n l r, hw, h => by
    obtain ⟨hn, hl, hr⟩ := wf_node.1 hw
    simp only [KBits.len] at h
    simp only [toKBytesAligned]
    split
    · rename_i hl8
      obtain ⟨a1, a2, a3⟩ := toKBytesAligned_spec l hl hl8
      obtain ⟨b1, b2, b3⟩ := toKBytesAligned_spec r hr (by omega)
      refine ⟨?_, rfl, ?_⟩
      · simp only [KBytes.wf, a1, b1, Bool.and_true, beq_iff_eq, KBytes.len] at *
        rw [a2, b2]; omega
      · simp [KBytes.toList, a3, b3, KBits.toList]
    · refine ⟨rfl, rfl, ?_⟩
      simp only [KBytes.toList, ← packed_toList_unpack]
      rw [show 8 * (n / 8) = n by omega, toList_read _ 0 n hw (by simp [KBits.len]),
        List.drop_zero, List.take_of_length_le]
      rw [length_toList _ hw]; simp [KBits.len]

theorem toKBytesAligned_ofKBytes : ∀ b : KBytes, (ofKBytes b).toKBytesAligned = b
  | .leaf n v => by simp [ofKBytes, toKBytesAligned]
  | .node n l r => by
    simp [ofKBytes, toKBytesAligned, len_ofKBytes, toKBytesAligned_ofKBytes l,
      toKBytesAligned_ofKBytes r]

theorem toKBytes?_isSome (t : KBits) : (t.toKBytes?).isSome = decide (t.len % 8 = 0) := by
  unfold toKBytes?; split <;> simp_all

theorem toKBytes?_spec (t : KBits) (ht : t.wf = true) {b : KBytes} (h : t.toKBytes? = some b) :
    b.wf = true ∧ 8 * b.len = t.len ∧ b.toList.flatMap octetBits = t.toList := by
  unfold toKBytes? at h
  split at h
  · cases h
    obtain ⟨h1, h2, h3⟩ := toKBytesAligned_spec t ht (by assumption)
    exact ⟨h1, by omega, h3⟩
  · cases h

theorem toKBytes?_ofKBytes (b : KBytes) : (ofKBytes b).toKBytes? = some b := by
  simp [toKBytes?, len_ofKBytes, toKBytesAligned_ofKBytes]

end Silmaril.Proofs.Prelude.Bits

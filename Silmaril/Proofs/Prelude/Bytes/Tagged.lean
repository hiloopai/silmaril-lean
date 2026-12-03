module

public import Silmaril.Prelude.Bytes.Tagged.Defs
public import Silmaril.Prelude.Bytes.Thms
public import Silmaril.Prelude.Bytes.Digits.Thms

/-! Proofs for `Silmaril.Prelude.Bytes.Tagged.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.Bytes.Tagged

open Silmaril Silmaril.TBytes

universe u v

variable {α : Type u} {β : Type v}

theorem kbytesN_get_eq {n : Nat} (b : KBytesN n) (i : Fin n) :
    some (b.get i) = b.toList[i.1]? := by
  have hi : i.1 < b.bytes.len := by rw [b.len]; exact i.2
  rw [KBytesN.toList, ← KBytes.get?_eq _ b.wf]
  simp [KBytes.get?, hi, KBytesN.get]

theorem tbytes_length : {n : Nat} → (t : TBytes α n) → t.bytes.length = n
  | _, .empty => rfl
  | _, .leaf .. => KBytes.length_unpack _ _
  | _, .node _ l r => by simp [bytes, tbytes_length l, tbytes_length r]

theorem tbytes_toList : {n : Nat} → (t : TBytes α n) → t.toKBytes.toList = t.bytes
  | _, .empty => rfl
  | _, .leaf .. => rfl
  | _, .node _ l r => by
    simp only [toKBytes, KBytes.toList, bytes, tbytes_toList l, tbytes_toList r]

theorem tbytes_ofKBytesN {n : Nat} (tag : α) (b : KBytesN n) :
    (ofKBytesN tag b).bytes = b.toList := by
  unfold ofKBytesN
  split
  · next h =>
    have hn : 0 + n ≤ b.bytes.len := by rw [b.len]; omega
    simp only [bytes]
    rw [KBytes.unpack_read _ b.wf hn, List.drop_zero, KBytesN.toList, List.take_of_length_le]
    rw [KBytes.length_toList _ b.wf, b.len]; exact Nat.le_refl _
  · next h =>
    have hn : n = 0 := by omega
    subst hn
    have hl : b.toList.length = 0 := by
      rw [KBytesN.toList, KBytes.length_toList _ b.wf, b.len]
    rw [List.eq_nil_of_length_eq_zero hl]
    rfl

theorem tbytes_mapTags (f : α → β) : {n : Nat} → (t : TBytes α n) → (t.mapTags f).bytes = t.bytes
  | _, .empty => rfl
  | _, .leaf .. => rfl
  | _, .node _ l r => by simp only [mapTags, bytes, tbytes_mapTags f l, tbytes_mapTags f r]

theorem tbytes_flatten : {n : Nat} → (t : TBytes α n) →
    t.bytes = (t.leaves.map Prod.snd).flatten
  | _, .empty => rfl
  | _, .leaf .. => by simp [bytes, leaves]
  | _, .node _ l r => by simp [bytes, leaves, tbytes_flatten l, tbytes_flatten r]

theorem tbytes_widths : {n : Nat} → (t : TBytes α n) → t.widths = t.leaves.map (·.2.length)
  | _, .empty => rfl
  | _, .leaf .. => by simp [widths, leaves, KBytes.length_unpack]
  | _, .node _ l r => by simp [widths, leaves, tbytes_widths l, tbytes_widths r]

theorem tbytes_sum_widths : {n : Nat} → (t : TBytes α n) → t.widths.sum = n
  | _, .empty => rfl
  | _, .leaf .. => by simp [widths]
  | _, .node _ l r => by simp [widths, tbytes_sum_widths l, tbytes_sum_widths r]

theorem tbytes_pos_widths : {n : Nat} → (t : TBytes α n) → ∀ {w : Nat}, w ∈ t.widths → 0 < w
  | _, .empty, _, h => by simp [widths] at h
  | _, .leaf _ _ _ hp, _, h => by simp only [widths, List.mem_singleton] at h; exact h ▸ hp
  | _, .node _ l r, _, h => by
    simp only [widths, List.mem_append] at h
    exact h.elim (tbytes_pos_widths l) (tbytes_pos_widths r)

theorem tbytes_toFn_iff {n : Nat} {a b : TBytes α n} : a ≈ b ↔ a.toFn = b.toFn := by
  constructor
  · intro h
    funext i
    simp only [toFn]
    rw [show a.bytes = b.bytes from h]
  · intro h
    show a.bytes = b.bytes
    apply List.ext_getElem (by rw [tbytes_length, tbytes_length])
    intro i hi _
    have hn : i < n := tbytes_length a ▸ hi
    have := congrFun h ⟨i, hn⟩
    simp only [toFn] at this
    rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0, this]

theorem partition_sound : {start stop : Nat} → {ss : List Span.Absolute} →
    partitionCheck start stop ss = true → start + (ss.map (·.length)).sum = stop
  | _, _, [], h => by simp [partitionCheck] at h; simp [h]
  | _, _, s :: ss, h => by
    simp only [partitionCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have ih := partition_sound h.2
    simp only [Span.Absolute.stop] at ih
    simp only [List.map_cons, List.sum_cons]
    omega

theorem partition_pos : {start stop : Nat} → {ss : List Span.Absolute} →
    partitionCheck start stop ss = true → ∀ {s}, s ∈ ss → 0 < s.length
  | _, _, [], _, _, hs => by simp at hs
  | _, _, x :: ss, h, s, hs => by
    simp only [partitionCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h.1.2
    · exact partition_pos h.2 hs

theorem partition_append : {a b c : Nat} → {xs ys : List Span.Absolute} →
    partitionCheck a b xs = true → partitionCheck b c ys = true →
    partitionCheck a c (xs ++ ys) = true
  | _, _, _, [], _, hx, hy => by
    simp only [partitionCheck, beq_iff_eq] at hx; subst hx; exact hy
  | _, _, _, x :: xs, _, hx, hy => by
    simp only [List.cons_append, partitionCheck, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, partition_append hx.2 hy⟩

theorem tbytes_leafSpans_lengths : {n : Nat} → (t : TBytes α n) → (s : Nat) →
    (t.leafSpans s).map (·.length) = t.widths
  | _, .empty, _ => rfl
  | _, .leaf .. , _ => rfl
  | _, .node _ l r, s => by
    simp [leafSpans, widths, tbytes_leafSpans_lengths l, tbytes_leafSpans_lengths r]

theorem tbytes_partition : {n : Nat} → (t : TBytes α n) → (s : Nat) →
    partitionCheck s (s + n) (t.leafSpans s) = true
  | _, .empty, _ => by simp [leafSpans, partitionCheck]
  | _, .leaf _ _ _ h, s => by simp [leafSpans, partitionCheck, Span.Absolute.stop, h]
  | _, .node (m := m) (n := k) _ l r, s => by
    simp only [leafSpans]
    have hr := tbytes_partition r (s + m)
    rw [Nat.add_assoc] at hr
    exact partition_append (tbytes_partition l s) hr

theorem tbytes_placed_node {src : List UInt8} {off : Nat} {tag : α} {m k : Nat}
    {l : TBytes α m} {r : TBytes α k} :
    Placed src off (node tag l r) ↔ Placed src off l ∧ Placed src (off + m) r := by
  simp only [Placed, bytes, List.take_add, List.drop_drop]
  constructor
  · rintro ⟨hb, he⟩
    have hlen : (List.take m (List.drop off src)).length = l.bytes.length := by
      rw [tbytes_length]; simp; omega
    have := List.append_inj he hlen
    exact ⟨⟨by omega, this.1⟩, ⟨by omega, this.2⟩⟩
  · rintro ⟨⟨_, hl⟩, ⟨hb, hr⟩⟩
    exact ⟨by omega, by rw [hl, hr]⟩

theorem tbytes_placed_trans {n m : Nat} {src : List UInt8} {off k : Nat} {t : TBytes α n}
    {c : TBytes β m} (ht : Placed src off t) (hc : Placed t.bytes k c) :
    Placed src (off + k) c := by
  obtain ⟨hb, he⟩ := ht
  obtain ⟨hcb, hce⟩ := hc
  rw [tbytes_length] at hcb
  refine ⟨by omega, ?_⟩
  rw [← hce, ← he, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem tbytes_placedCheck {n w : Nat} {src : KBytes} {off : Nat} {t : TBytes α n}
    (h : placedCheck w src off t = true) : Placed src.toList off t := by
  simp only [placedCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hwf, hle⟩, hs⟩ := h
  have := KBytes.toList_eq_of_sameBytes w _ _ (KBytes.wf_slice src off n hwf hle)
    (wf_toKBytes t) hs
  rw [KBytes.toList_slice src off n hwf hle, tbytes_toList] at this
  exact ⟨by rw [KBytes.length_toList src hwf]; exact hle, this⟩

end Silmaril.Proofs.Prelude.Bytes.Tagged

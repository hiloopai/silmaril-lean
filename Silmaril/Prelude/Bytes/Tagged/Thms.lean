module

public import Silmaril.Prelude.Bytes.Tagged.Defs
public import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Prelude.Bytes.Tagged

/-! # Tagged byte trees: laws

Every statement is about the byte denotation `TBytes.bytes`. Tags appear only where a
statement is explicitly about them (`leaves`). Longer proofs are in
`Silmaril.Proofs.Prelude.Bytes.Tagged`.

* Conversions: `KBytesN` and `TBytes` erase to `KBytes` with the right bytes and length.
* Byte equivalence: the setoid, `toFn`, bounded slices and tag-free readers.
* Invariance: a reader factoring through `bytes` is `Invariant`; a functional recognizer
  has a unique output on byte-equivalent trees. Neither claims unique tagged syntax.
* Shape: leaf spans form a checked ordered partition; two trees with the same leaf bytes
  denote the same bytes; a balanced offset index (`KBytes.canon`) commutes with the tree.
* Placement: absolute position facts compose with relative ones, and `placedCheck` is sound.
-/

@[expose] public section

namespace Silmaril

open Silmaril.Proofs.Prelude.Bytes.Tagged

universe u v w

namespace KBytesN

variable {n : Nat}

theorem length_toList (b : KBytesN n) : b.toList.length = n := by
  rw [toList, KBytes.length_toList b.bytes b.wf, b.len]

theorem get_eq (b : KBytesN n) (i : Fin n) : some (b.get i) = b.toList[i.1]? :=
  kbytesN_get_eq b i

end KBytesN

namespace TBytes

variable {α : Type u} {β : Type v} {γ : Type w} {n : Nat}

/-! ## Denotation and conversions -/

theorem length_bytes (t : TBytes α n) : t.bytes.length = n := tbytes_length t

theorem toList_toKBytes (t : TBytes α n) : t.toKBytes.toList = t.bytes := tbytes_toList t

theorem toList_toKBytesN (t : TBytes α n) : t.toKBytesN.toList = t.bytes := toList_toKBytes t

theorem bytes_ofKBytesN (tag : α) (b : KBytesN n) : (ofKBytesN tag b).bytes = b.toList :=
  tbytes_ofKBytesN tag b

theorem bytes_empty : (empty : TBytes α 0).bytes = [] := rfl

/-- The append law. -/
theorem bytes_append (tag : α) {m n : Nat} (a : TBytes α m) (b : TBytes α n) :
    (append tag a b).bytes = a.bytes ++ b.bytes := rfl

theorem bytes_mapTags (f : α → β) (t : TBytes α n) : (t.mapTags f).bytes = t.bytes :=
  tbytes_mapTags f t

theorem bytes_eraseTags (t : TBytes α n) : t.eraseTags.bytes = t.bytes := bytes_mapTags _ t

theorem bytes_eq_flatten_leaves (t : TBytes α n) : t.bytes = (t.leaves.map Prod.snd).flatten :=
  tbytes_flatten t

theorem widths_eq_leaves (t : TBytes α n) : t.widths = t.leaves.map (·.2.length) :=
  tbytes_widths t

theorem sum_widths (t : TBytes α n) : t.widths.sum = n := tbytes_sum_widths t

theorem pos_of_mem_widths (t : TBytes α n) {w : Nat} (h : w ∈ t.widths) : 0 < w :=
  tbytes_pos_widths t h

/-! ## Bytes as a function and as bounded windows -/

theorem toFn_eq (t : TBytes α n) (i : Fin n) :
    t.toFn i = t.bytes[i.1]'(by rw [length_bytes]; exact i.2) :=
  (List.getElem_eq_getD 0).symm

theorem byteEq_iff {a b : TBytes α n} : a ≈ b ↔ a.bytes = b.bytes := Iff.rfl

/-- Same bytes iff the same function `Fin n → UInt8`. -/
theorem byteEq_iff_toFn {a b : TBytes α n} : a ≈ b ↔ a.toFn = b.toFn := tbytes_toFn_iff

/-- A bounded slice of the erased tree is the window of the bytes. -/
theorem toList_slice (t : TBytes α n) {off w : Nat} (h : off + w ≤ n) :
    (t.toKBytes.slice off w).toList = (t.bytes.drop off).take w := by
  rw [KBytes.toList_slice _ _ _ (wf_toKBytes t) (by rw [len_toKBytes]; exact h), toList_toKBytes]

theorem readLE_eq (t : TBytes α n) (off w : Nat) :
    t.readLE off w = if off + w ≤ n then some (KBytes.leVal ((t.bytes.drop off).take w))
      else none := by
  rw [readLE, KBytes.readLE_eq _ (wf_toKBytes t), toList_toKBytes, length_bytes]

/-! ## Invariance -/

/-- A reader that factors through the bytes on `P`-valid trees is invariant there. -/
theorem invariant_of_factor {P : TBytes α n → Prop} {f : TBytes α n → β}
    (g : List UInt8 → β) (h : ∀ t, P t → f t = g t.bytes) : Invariant P f :=
  fun a b ha hb hab => by rw [h a ha, h b hb]; exact congrArg g hab

theorem Invariant.mono {P Q : TBytes α n → Prop} {f : TBytes α n → β}
    (hf : Invariant P f) (hQ : ∀ t, Q t → P t) : Invariant Q f :=
  fun _ _ ha hb hab => hf (hQ _ ha) (hQ _ hb) hab

theorem Invariant.comp {P : TBytes α n → Prop} {f : TBytes α n → β} (hf : Invariant P f)
    (g : β → γ) : Invariant P (g ∘ f) :=
  fun _ _ ha hb hab => congrArg g (hf ha hb hab)

/-- The tag-erasing reader `readLE` is invariant on all trees. -/
theorem readLE_invariant (off w : Nat) :
    Invariant (fun _ => True) (fun t : TBytes α n => t.readLE off w) :=
  invariant_of_factor (fun bs => if off + w ≤ n then some (KBytes.leVal ((bs.drop off).take w))
    else none) fun t _ => readLE_eq t off w

/-- Erasing tags and reading the bytes is invariant on all trees. -/
theorem eraseTags_bytes_invariant :
    Invariant (fun _ => True) (fun t : TBytes α n => t.eraseTags.bytes) :=
  invariant_of_factor id fun t _ => bytes_eraseTags t

theorem Denoted.lift_mk (f : TBytes α n → β) (h : Invariant (fun _ => True) f)
    (t : TBytes α n) : Denoted.lift f h (Quotient.mk _ t) = f t := rfl

/-! ## Shape certificates -/

/-- A checked partition covers `[start, stop)` exactly. -/
theorem stop_of_partitionCheck {start stop : Nat} {ss : List Span.Absolute}
    (h : partitionCheck start stop ss = true) : start + (ss.map (·.length)).sum = stop :=
  partition_sound h

/-- Every piece of a checked partition has positive width. -/
theorem pos_of_partitionCheck {start stop : Nat} {ss : List Span.Absolute}
    (h : partitionCheck start stop ss = true) {s : Span.Absolute} (hs : s ∈ ss) : 0 < s.length :=
  partition_pos h hs

theorem lengths_leafSpans (t : TBytes α n) (s : Nat) :
    (t.leafSpans s).map (·.length) = t.widths := tbytes_leafSpans_lengths t s

/-- The leaves of every tree form a valid primary partition at any start. -/
theorem partitionCheck_leafSpans (t : TBytes α n) (s : Nat) :
    partitionCheck s (s + n) (t.leafSpans s) = true := tbytes_partition t s

/-- Two trees over the same leaf bytes (any tags, any shapes) denote the same bytes. -/
theorem bytes_eq_of_leaves {a : TBytes α n} {b : TBytes β n}
    (h : a.leaves.map Prod.snd = b.leaves.map Prod.snd) : a.bytes = b.bytes := by
  rw [bytes_eq_flatten_leaves, bytes_eq_flatten_leaves, h]

/-- A balanced offset index over the erased bytes answers reads as the logical tree does. -/
theorem read_canon (c : Nat) (t : TBytes α n) {off w : Nat} (h : off + w ≤ n) :
    (t.toKBytes.canon c).read off w = KBytes.leVal ((t.bytes.drop off).take w) := by
  have hw := wf_toKBytes t
  rw [KBytes.read_eq _ _ _ (KBytes.wf_canon c _ hw), KBytes.toList_canon c _ hw,
    toList_toKBytes]
  rw [← KBytes.length_toList _ (KBytes.wf_canon c _ hw), KBytes.toList_canon c _ hw,
    toList_toKBytes, length_bytes]
  exact h

/-! ## Placement -/

theorem Placed.bounds {src : List UInt8} {off : Nat} {t : TBytes α n} (h : Placed src off t) :
    off ≤ off + n ∧ off + n ≤ src.length := ⟨Nat.le_add_right _ _, h.1⟩

/-- A node is placed iff its children are placed side by side. -/
theorem placed_node_iff {src : List UInt8} {off : Nat} (tag : α) {m k : Nat}
    {l : TBytes α m} {r : TBytes α k} :
    Placed src off (node tag l r) ↔ Placed src off l ∧ Placed src (off + m) r :=
  tbytes_placed_node

/-- Relative placement composes with absolute placement: a child at offset `k` inside the
bytes of `t` sits at `off + k` wherever `t` sits at `off`. -/
theorem Placed.trans {src : List UInt8} {off k m : Nat} {t : TBytes α n} {c : TBytes β m}
    (ht : Placed src off t) (hc : Placed t.bytes k c) : Placed src (off + k) c :=
  tbytes_placed_trans ht hc

/-- Placement depends only on the bytes, so a byte-equivalent subtree is placed too. -/
theorem Placed.congr {src : List UInt8} {off : Nat} {a b : TBytes α n} (h : Placed src off a)
    (hab : a ≈ b) : Placed src off b := ⟨h.1, h.2.trans hab⟩

theorem placed_of_placedCheck {w : Nat} {src : KBytes} {off : Nat} {t : TBytes α n}
    (h : placedCheck w src off t = true) : Placed src.toList off t :=
  tbytes_placedCheck h

/-- Parsing the bytes is invariant on all trees. -/
theorem parse_invariant (p : List UInt8 → Option β) :
    Invariant (fun _ => True) (fun t : TBytes α n => p t.bytes) :=
  invariant_of_factor p fun _ _ => rfl

end TBytes

/-! ## Recognizers -/

namespace Recognizer

variable {α : Type u} {β : Type v} {n : Nat}

theorem functional_ofParse (p : List UInt8 → Option β) :
    Functional (ofParse p) :=
  fun _ _ _ hy hz => Option.some.inj (hy.symm.trans hz)

/-- A functional recognizer gives byte-equivalent trees the same observable output. It says
nothing about their tags or shapes. -/
theorem output_unique {R : List UInt8 → β → Prop} (hR : Functional R)
    {a b : TBytes α n} (hab : a ≈ b) {y z : β} (ha : R a.bytes y) (hb : R b.bytes z) : y = z :=
  hR ha (hab ▸ hb)

end Recognizer

end Silmaril

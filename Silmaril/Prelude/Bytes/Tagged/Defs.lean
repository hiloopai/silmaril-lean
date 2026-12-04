module

public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
public import Silmaril.Prelude.Span.Defs

/-! # Length-indexed, tagged byte trees (`Silmaril.TBytes`)

An additive representation for parsing experiments over kernel bytes. It sits beside
`KBytes` and does not change it.

* `KBytesN n` is a well-formed `KBytes` (`wf`) whose cached length is `n`.
* `TBytes α n` is a binary tree denoting exactly `n` bytes. Every leaf and every branch
  carries a tag `a : α`. Leaves are packed little-endian like `KBytes.leaf`, have an
  arbitrary positive width (no grid), and carry the proof `0 < width`. `empty` is the
  only zero-length tree. A branch of an `m`-byte and an `n`-byte tree has `m + n` bytes,
  so lengths are a type index and need no cached field or `wf` check.

Tags are chosen freely by the producer (a lexer class, a CST rule, a page number, `Unit`).
Nothing here makes tags a function of the bytes, so two trees with the same bytes may carry
different tags and different shapes. The byte meaning is `bytes`; the same-bytes relation
is the setoid `TBytes.byteSetoid α n`. Observations that ignore tags (`toKBytes`, `readLE`,
`eraseTags` followed by `bytes`) respect it. A tag-reading function does not in general;
`TBytes.Invariant` states the condition and `TBytes.Denoted.lift` uses it, so there is no
quotient eliminator without a congruence proof.

Content is position-free: a tree records widths, never absolute offsets. Moving an unchanged
subtree reuses the same definition. Its absolute position in a source is a separate fact,
`TBytes.Placed` (see `Silmaril.Prelude.Bytes.Tagged.Thms`), checked by `TBytes.placedCheck`.
A digest of a subtree may serve as a cache key for that reuse but is not a proof of equality.

Theorems are in `Silmaril.Prelude.Bytes.Tagged.Thms`; the HDD bridge is
`Silmaril.Machine.HDD.Tagged`.
-/

@[expose] public section

namespace Silmaril

universe u v

/-- A well-formed `KBytes` holding exactly `n` bytes. -/
structure KBytesN (n : Nat) where
  bytes : KBytes
  wf : bytes.wf = true
  len : bytes.len = n

namespace KBytesN

/-- Index an existing well-formed tree by its cached length. -/
def ofKBytes (t : KBytes) (h : t.wf = true) : KBytesN t.len := ⟨t, h, rfl⟩

/-- The bytes, in order. -/
def toList {n : Nat} (b : KBytesN n) : List UInt8 := b.bytes.toList

/-- Byte `i`. -/
def get {n : Nat} (b : KBytesN n) (i : Fin n) : UInt8 := UInt8.ofNat (b.bytes.byte i)

end KBytesN

/-- A binary tree of `n` bytes with a tag on every leaf and branch. -/
inductive TBytes (α : Type u) : Nat → Type u where
  /-- No bytes. -/
  | empty : TBytes α 0
  /-- `width > 0` bytes; byte `i` is `val / 256 ^ i % 256` (as `KBytes.leaf`). -/
  | leaf (tag : α) (width val : Nat) (pos : 0 < width) : TBytes α width
  /-- The bytes of `left` then `right`. -/
  | node (tag : α) {m n : Nat} (left : TBytes α m) (right : TBytes α n) : TBytes α (m + n)

namespace TBytes

variable {α : Type u} {β : Type v} {n : Nat}

/-- The bytes, in order: the denotation every theorem refers to. -/
def bytes : {n : Nat} → TBytes α n → List UInt8
  | _, empty => []
  | _, leaf _ w v _ => KBytes.unpack w v
  | _, node _ l r => l.bytes ++ r.bytes

/-- Byte erasure to `KBytes`: same shape, tags dropped, caches from the index. -/
def toKBytes : {n : Nat} → TBytes α n → KBytes
  | _, empty => .leaf 0 0
  | _, leaf _ w v _ => .leaf w v
  | _, node (m := m) (n := n) _ l r => .node (m + n) l.toKBytes r.toKBytes

/-- Concatenation with a tag for the new branch. -/
def append (tag : α) {m n : Nat} (a : TBytes α m) (b : TBytes α n) : TBytes α (m + n) :=
  node tag a b

/-- Change every tag, keeping shape and bytes. -/
def mapTags (f : α → β) : {n : Nat} → TBytes α n → TBytes β n
  | _, empty => empty
  | _, leaf a w v h => leaf (f a) w v h
  | _, node a l r => node (f a) (l.mapTags f) (r.mapTags f)

/-- Forget the tags. -/
def eraseTags {n : Nat} (t : TBytes α n) : TBytes Unit n := t.mapTags fun _ => ()

/-- The tag at the root, if any. -/
def tag? : {n : Nat} → TBytes α n → Option α
  | _, empty => none
  | _, leaf a _ _ _ => some a
  | _, node a _ _ => some a

/-- The leaves, left to right, with their tags and bytes. -/
def leaves : {n : Nat} → TBytes α n → List (α × List UInt8)
  | _, empty => []
  | _, leaf a w v _ => [(a, KBytes.unpack w v)]
  | _, node _ l r => l.leaves ++ r.leaves

/-- The number of leaves. -/
def leafCount : {n : Nat} → TBytes α n → Nat
  | _, empty => 0
  | _, leaf .. => 1
  | _, node _ l r => l.leafCount + r.leafCount

/-- The leaf widths, left to right: the relative primary token partition. -/
def widths : {n : Nat} → TBytes α n → List Nat
  | _, empty => []
  | _, leaf _ w _ _ => [w]
  | _, node _ l r => l.widths ++ r.widths

/-- The absolute spans of the leaves when the tree starts at `start`. -/
def leafSpans : {n : Nat} → TBytes α n → Nat → List Span.Absolute
  | _, empty, _ => []
  | _, leaf _ w _ _, s => [⟨s, w⟩]
  | _, node (m := m) _ l r, s => l.leafSpans s ++ r.leafSpans (s + m)

/-- One leaf holding a well-formed `KBytesN` (or `empty` for zero bytes). -/
def ofKBytesN (tag : α) {n : Nat} (b : KBytesN n) : TBytes α n :=
  if h : 0 < n then leaf tag n (b.bytes.read 0 n) h
  else (Nat.eq_zero_of_not_pos h) ▸ empty

theorem len_toKBytes : {n : Nat} → (t : TBytes α n) → t.toKBytes.len = n
  | _, empty => rfl
  | _, leaf .. => rfl
  | _, node .. => rfl

theorem wf_toKBytes : {n : Nat} → (t : TBytes α n) → t.toKBytes.wf = true
  | _, empty => rfl
  | _, leaf .. => rfl
  | _, node _ l r => by
    have hl := len_toKBytes l
    have hr := len_toKBytes r
    simp only [toKBytes, KBytes.wf, hl, hr, wf_toKBytes l, wf_toKBytes r, beq_self_eq_true,
      Bool.and_self]

/-- The bytes as a well-formed indexed `KBytes`. -/
def toKBytesN {n : Nat} (t : TBytes α n) : KBytesN n := ⟨t.toKBytes, wf_toKBytes t, len_toKBytes t⟩

/-- Byte `i`, as a function on `Fin n` (`toFn_eq`: the `i`-th element of `bytes`). -/
def toFn {n : Nat} (t : TBytes α n) (i : Fin n) : UInt8 := t.bytes.getD i 0

/-- The little-endian value of `w` bytes at `off`, if in range. Reads no tag. -/
def readLE {n : Nat} (t : TBytes α n) (off w : Nat) : Option Nat := t.toKBytes.readLE off w

/-! ## Byte equivalence -/

/-- Same denoted bytes, whatever the tags and shapes. -/
def ByteEq {n : Nat} (a b : TBytes α n) : Prop := a.bytes = b.bytes

/-- The same-length setoid of equal denoted bytes. -/
instance byteSetoid (α : Type u) (n : Nat) : Setoid (TBytes α n) where
  r := ByteEq
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- `n` bytes up to tags and shape. -/
abbrev Denoted (α : Type u) (n : Nat) := Quotient (byteSetoid α n)

/-- `f` agrees on byte-equivalent trees that satisfy `P`. This is the congruence a reader
must prove; tags are free, so a tag-reading `f` usually fails it. -/
def Invariant {n : Nat} (P : TBytes α n → Prop) (f : TBytes α n → β) : Prop :=
  ∀ ⦃a b : TBytes α n⦄, P a → P b → a ≈ b → f a = f b

/-- Descend to the quotient, given invariance on all trees. -/
def Denoted.lift {n : Nat} (f : TBytes α n → β) (h : Invariant (fun _ => True) f) :
    Denoted α n → β :=
  Quotient.lift f fun _ _ hab => h trivial trivial hab

/-! ## Placement and checked shape facts -/

/-- `t` occurs at absolute offset `off` of `src`: in bounds, with the same bytes. This is
the placement fact kept apart from the position-free content `t`. -/
def Placed {n : Nat} (src : List UInt8) (off : Nat) (t : TBytes α n) : Prop :=
  off + n ≤ src.length ∧ (src.drop off).take n = t.bytes

/-- A kernel-evaluable sufficient check of `Placed src.toList off t`, comparing `w`-byte
windows (`KBytes.sameBytes`). Soundness is `placed_of_placedCheck`; completeness is not
claimed (for example `w = 0` rejects every nonempty `t`). -/
def placedCheck (w : Nat) (src : KBytes) (off : Nat) {n : Nat} (t : TBytes α n) : Bool :=
  src.wf && decide (off + n ≤ src.len) && KBytes.sameBytes w (src.slice off n) t.toKBytes

/-- Spans form an ordered, gap-free partition of `[start, stop)` into positive-width
pieces. Trivia and gaps must be tokens of their own. -/
def partitionCheck : Nat → Nat → List Span.Absolute → Bool
  | start, stop, [] => start == stop
  | start, stop, s :: ss => s.start == start && 0 < s.length && partitionCheck s.stop stop ss

end TBytes

/-! ## Recognizers -/

/-- A recognizer relation whose observable output is unique for each byte string. -/
def Recognizer.Functional {β : Type v} (R : List UInt8 → β → Prop) : Prop :=
  ∀ ⦃xs : List UInt8⦄ ⦃y z : β⦄, R xs y → R xs z → y = z

/-- The graph of a parse function: always a functional recognizer. -/
def Recognizer.ofParse {β : Type v} (p : List UInt8 → Option β) (xs : List UInt8) (y : β) :
    Prop := p xs = some y

end Silmaril

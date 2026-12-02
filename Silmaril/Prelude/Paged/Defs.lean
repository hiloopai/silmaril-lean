module

public import Silmaril.Prelude.BinTree.Defs
import Silmaril.Prelude.BinTree.Thms
import Silmaril.Proofs.Prelude.Paged.Lists

/-! # Paged bytes: a logical length over fixed-width pages

Storage often holds a byte string as fixed-width pages: 1024-byte BLAKE3 chunks, 4 KiB storage
pages, and so on. The string's length is often not a multiple of the width. This module fixes one
canonical representation, generic in the page type.

* `ByteView P width` is a lawful fixed-width byte view. Every `P` is `width` bytes (`bytes`), and
  every `width`-byte list is the bytes of exactly one `P` (`ofBytes`). It says nothing about how
  `P` is stored (a bounded `Nat`, sectors, a vector).
* `PageTree α n` is `LBTree α n` (left-balanced with exactly `n` leaves) plus an `empty` tree at
  `n = 0`. `LBTree` has no tree with zero leaves.
* `PagedBytes P` is a **logical size** and a `PageTree P (pageCount width size)` of pages. The page
  count is minimal (`⌈size / width⌉`), and the bytes past `size` are zero (`zero_suffix`). The
  message is `toBytes`, the first `size` bytes. The zero bytes are padding, not message bytes. The
  empty string has no pages.

`PagedBytes.ofBytes` builds the representation of a byte list. `Silmaril.Prelude.Paged.Thms`
proves the round trips (`toBytes_ofBytes`, `ofBytes_toBytes`), so every `PagedBytes` is the
representation of exactly one byte list.
-/

@[expose] public section

namespace Silmaril

universe u

/-- A lawful fixed-width byte view: each value is `width` bytes, and each `width`-byte list is the
bytes of exactly one value. -/
class ByteView (P : Type u) (width : outParam Nat) where
  bytes : P → List UInt8
  ofBytes : List UInt8 → P
  width_pos : 0 < width
  length_bytes : ∀ p, (bytes p).length = width
  bytes_ofBytes : ∀ bs, bs.length = width → bytes (ofBytes bs) = bs
  ofBytes_bytes : ∀ p, ofBytes (bytes p) = p

/-- A left-balanced tree with exactly `n` leaves, or the empty tree when `n = 0`. -/
inductive PageTree (α : Type u) : Nat → Type u where
  | empty : PageTree α 0
  | tree {n : Nat} (t : LBTree α n) : PageTree α n

namespace PageTree

variable {α : Type u}

/-- The leaves, left to right. -/
def toList {n : Nat} : PageTree α n → List α
  | .empty => []
  | .tree t => t.leaves

/-- The tree with leaves `f 0, …, f (n - 1)`. -/
def ofFn (f : Nat → α) : (n : Nat) → PageTree α n
  | 0 => .empty
  | n + 1 => .tree (LBTree.ofFn f (n + 1) (Nat.succ_pos n) 0)

def map {β : Type u} (f : α → β) {n : Nat} : PageTree α n → PageTree β n
  | .empty => .empty
  | .tree t => .tree (t.map f)

theorem toList_ofFn (f : Nat → α) (n : Nat) : (ofFn f n).toList = (List.range n).map f := by
  cases n with
  | zero => simp [ofFn, toList]
  | succ n =>
    show (LBTree.ofFn f (n + 1) _ 0).toBinTree.leaves = _
    rw [LBTree.toBinTree_ofFn, BinTree.leaves_balanced _ _ (Nat.succ_pos n), List.range_eq_range']

end PageTree

/-- The number of `width`-byte pages that hold `size` bytes: `⌈size / width⌉`. -/
def pageCount (width size : Nat) : Nat := (size + width - 1) / width

/-- `bs` followed by zeros, up to length `width`. -/
def padTo (width : Nat) (bs : List UInt8) : List UInt8 := bs ++ List.replicate (width - bs.length) 0

/-- Byte strings as a logical size and a minimal left-balanced tree of zero-padded pages. -/
structure PagedBytes (P : Type u) {width : Nat} [ByteView P width] where
  /-- The number of message bytes. -/
  size : Nat
  /-- `⌈size / width⌉` pages in stream order. -/
  pages : PageTree P (pageCount width size)
  /-- The bytes past `size` are zero. -/
  zero_suffix : (pages.toList.flatMap ByteView.bytes).drop size =
    List.replicate (width * pageCount width size - size) 0

namespace PagedBytes

variable {P : Type u} {width : Nat} [ByteView P width]

/-- The pages, in stream order. -/
def pageList (x : PagedBytes P) : List P := x.pages.toList

/-- All page bytes: the message, then zero padding. -/
def padded (x : PagedBytes P) : List UInt8 := x.pageList.flatMap ByteView.bytes

/-- The message: the first `size` bytes. -/
def toBytes (x : PagedBytes P) : List UInt8 := x.padded.take x.size

/-- Page `i` of `bs`: bytes `[width i, width i + width)`, padded with zeros. -/
def pageOf (bs : List UInt8) (i : Nat) : P := ByteView.ofBytes (padTo width ((bs.drop (width * i)).take width))

/-- The paged representation of a byte list. -/
def ofBytes (bs : List UInt8) : PagedBytes P where
  size := bs.length
  pages := PageTree.ofFn (pageOf bs) _
  zero_suffix := by
    rw [PageTree.toList_ofFn]
    exact Proofs.Prelude.Paged.drop_flatMap_pieces _ _ (ByteView.width_pos P) ByteView.bytes_ofBytes bs

/-- The empty byte string: no pages. -/
def empty : PagedBytes P := ofBytes []

end PagedBytes

end Silmaril

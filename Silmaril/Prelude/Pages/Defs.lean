module

public import Silmaril.Prelude.Page.Thms
public import Silmaril.Prelude.Pages.Coll

/-! # Page framing: exact-length KBytes splitting into pages

## Foundation (PR #6714)

`PageLike (P : Type u) (n : outParam Nat)`, `KBytesPage n`, `SizedList n`,
`GetSetSame`, `GetSetOther`, `SetToList` are defined in
`Silmaril.Prelude.Page`.  This module depends on them without duplicating.

## What this module adds

- `abbrev KPage := KBytesPage` — backward-compatible alias.
- `PageColl` — generic collection interface over `List`, `Array`, `KTokens`
  (see `Pages.Coll`).
- `FramedKBytes n` — framing result.
- `KBytes.frameFullAux` / `KBytes.frame` — rope-slicing framer.

## Framing algorithm

`KBytes.frame b hb n hn` splits a well-formed `KBytes` into `⌈b.len/n⌉`
pages of exactly `n` bytes each.

`KBytes.slice` traverses the rope structure: for `node` nodes whose child
span falls entirely inside the requested range the child tree is shared with
no allocation (O(1) constructor visit).  **At leaf boundaries**,
`slice (leaf _ v) off w` returns `leaf w ((v >>> (8 * off)) % 2^(8*w))`.
This is **O(1) constructor visits** in the tree structure, but the shift and
modulo on the packed `Nat` are **O(W/w)** where W = 8·(leaf byte count) and
w is the machine word width; they are not byte-by-byte loops but do perform
big-Nat arithmetic on the packed representation.  Bytes are decoded to
`List UInt8` only when `PageLike.toList`, `PageLike.get`, or `KBytes.read`
is called on a page.

The partial last page, when `b.len % n ≠ 0`, is padded with `KBytes.zeros`.

## Complexity

Let `numFull = b.len / n`, `d` = tree depth of `b`, `c` = leaf byte count.

| Operation | Constructor visits | Big-Nat arithmetic |
|-----------|-------------------|-------------------|
| `KBytes.slice` per page | O(d) | O(c/w) per leaf boundary |
| Full framing (`frameFullAux`) | O(numFull · d) | O(numFull · c/w) |
| `KTokens.ofList` balanced build | O(numFull) | O(1) (pointer ops) |
| `KTokens.get?` random access | O(log numFull) | O(1) |
| `PageLike.toList` / `get` | O(d) descent | O(c/w) leaf decode |

- Pages assembled into O(log numFull)-depth balanced tree by `KTokens.ofList`
  (divide-and-conquer); avoids O(numFull²) cost of plain left-fold.
- Bytes decoded only on `PageLike.toList` / `PageLike.get` / `KBytes.read`.

## Zero-page policy

Framing requires `0 < n`.  With `n = 0` the hypothesis `hn : 0 < 0` is
unprovable.

## Exact alignment

When `n ∣ b.len` there is no partial page and `pages.size * n = b.len`.
Trailing zero bytes in `b` are real data, not padding; they round-trip.
-/

@[expose] public section

namespace Silmaril

/-- Backward-compatible alias: `KPage n = KBytesPage n`. -/
abbrev KPage (n : Nat) := KBytesPage n

/-! ## FramedKBytes: a KBytes split into pages -/

/-- A `KBytes` split into fixed-size pages of `n` bytes each, backed by a
balanced left-join `KTokens` tree for O(log numPages) random access. -/
structure FramedKBytes (n : Nat) where
  /-- Page collection: each page is a `KBytesPage n` (exactly `n` bytes). -/
  pages : KTokens (KBytesPage n)
  /-- Original byte count before framing. -/
  logicalLen : Nat
  /-- Logical length ≤ capacity (pages may include zero-padding). -/
  logicalLen_le : logicalLen ≤ KTokens.size pages * n

/-! ## KBytes.frame: split into pages -/

namespace KBytes

/-- Build full pages from `b` starting at byte offset `off`, up to `fuel` pages.
Stops when `off + n > b.len`.  Each page is `b.slice off n` as a `KBytesPage n`.

**Cost**: O(fuel · depth(b)) slice operations.  At `leaf` boundaries each `slice`
does O(1) packed-Nat bit arithmetic.  Inner subtrees within the page range are
shared.  Bytes are not decoded to `List UInt8` here. -/
def frameFullAux (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    Nat → Nat → List (KBytesPage n)
  | 0, _ => []
  | fuel + 1, off =>
    if h : off + n ≤ b.len then
      ⟨b.slice off n, KBytes.wf_slice b off n hb h, KBytes.len_slice b off n⟩
        :: frameFullAux b hb n hn fuel (off + n)
    else []

/-- Frame a well-formed `KBytes` into pages of size `n ≥ 1`.

Full pages use `KBytes.slice` (rope tree descent; leaf-boundary bit arithmetic
but no byte-list decode).  The partial last page, when `b.len % n ≠ 0`, is
padded with `KBytes.zeros`.  Pages are assembled into a balanced left-join tree
via `KTokens.ofList` to avoid O(n²) left-fold cost. -/
def frame (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) : FramedKBytes n :=
  let numFull := b.len / n
  let tailLen := b.len % n
  let fullList := frameFullAux b hb n hn numFull 0
  have h_full_len : fullList.length = numFull := by
    show (frameFullAux b hb n hn numFull 0).length = numFull
    suffices ∀ k off : Nat, off + k * n ≤ b.len →
        (frameFullAux b hb n hn k off).length = k by
      exact this numFull 0 (by simp; exact Nat.div_mul_le_self b.len n)
    intro k; induction k with
    | zero => simp [frameFullAux]
    | succ k ih =>
      intro off h
      have hkn : (k + 1) * n = k * n + n := Nat.succ_mul k n
      simp only [frameFullAux, dite_eq_left (show off + n ≤ b.len by omega),
        List.length_cons, ih (off + n) (by omega)]
  if htail : tailLen = 0 then
    -- Exact alignment: b.len = numFull * n, no padding needed.
    ⟨KTokens.ofList fullList, b.len,
     by
       rw [KTokens.size_eq, KTokens.toList_ofList, h_full_len]
       -- Goal: b.len ≤ numFull * n.
       -- omega treats every product as an opaque atom; build an explicit linear
       -- chain so that numFull*n, b.len/n*n, and n*(b.len/n) all meet.
       have hkey : numFull * n + tailLen = b.len := by
         show b.len / n * n + b.len % n = b.len
         have hcomm : b.len / n * n = n * (b.len / n) := Nat.mul_comm _ _
         have heq   := Nat.div_add_mod b.len n
         omega
       omega⟩
  else
    -- Partial last page: `tailLen` real bytes followed by `n - tailLen` zero bytes.
    let off      := numFull * n
    let tailSl   := b.slice off tailLen
    have h_tbd   : off + tailLen ≤ b.len := by
      have h_eq : numFull * n + tailLen = b.len := by
        have := Nat.div_add_mod b.len n; rw [Nat.mul_comm] at this; exact this
      exact Nat.le_of_eq h_eq
    have h_tlt   : tailLen < n := Nat.mod_lt b.len hn
    let lastPage : KBytesPage n :=
      ⟨tailSl ++ KBytes.zeros (n - tailLen),
       KBytes.wf_append (KBytes.wf_slice b off tailLen hb h_tbd) rfl,
       by
         have h1 : tailSl.len = tailLen := KBytes.len_slice b off tailLen
         change tailSl.len + (n - tailLen) = n
         omega⟩
    ⟨KTokens.ofList (fullList ++ [lastPage]), b.len,
     by
       rw [KTokens.size_eq, KTokens.toList_ofList, List.length_append, List.length_singleton,
           h_full_len]
       -- Goal: b.len ≤ (numFull + 1) * n.
       -- Build an explicit linear chain through all product atoms.
       have hkey : numFull * n + tailLen = b.len := by
         show b.len / n * n + b.len % n = b.len
         have hcomm : b.len / n * n = n * (b.len / n) := Nat.mul_comm _ _
         have heq   := Nat.div_add_mod b.len n
         omega
       have h_suc : (numFull + 1) * n = numFull * n + n := Nat.succ_mul numFull n
       have hlt   : tailLen < n := Nat.mod_lt b.len hn
       omega⟩

end KBytes

end Silmaril

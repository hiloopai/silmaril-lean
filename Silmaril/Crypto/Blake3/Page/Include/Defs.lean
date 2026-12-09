module

public import Silmaril.Crypto.Blake3.Page.Paged.Defs
public import Silmaril.Crypto.Blake3.Page.Swar.Defs

/-! # Emission boundary for files as `PagedBytes`

`blake3_pages_def` (`Silmaril.Crypto.Blake3.Page.Include.Elab`) writes a file out as named page
literals and chunk chaining values. These definitions are what it emits against. They are generic in
the page type (any lawful `ByteView` with a `ChunkView`) and add no storage representation of their
own: the storage is `PagedBytes P` (`Silmaril.Prelude.Paged`), and the hash is
`PagedBytes.blake3HashSwar` (`Silmaril.Crypto.Blake3.Page.Paged`).

* `chunksPadded size chunks`: each chunk's number is below `2 ^ (8 · its logical length)`.
  `PagedBytes.ofChunkPages` (in `Thms`, since it needs a proof) builds a `PagedBytes` from pages
  and this check. The kernel discharges `zero_suffix` without decoding a byte.
* `PagedInput.chunkCVs`: the chunk chaining values in order, by structural recursion over the
  pages. `PagedInput.rootOfCVs` is the root output from such a list, with the left-balanced split
  done by `take`/`drop`. With more than one chunk it is the ROOT-flagged parent of the two subtree
  folds. With one chunk it is the ROOT-flagged chunk output, and no chaining value is used.

`Silmaril.Crypto.Blake3.Page.Include.Thms` proves `x.blake3HashSwar = digestBytes root.toCV` from
`x.blake3Input.chunkCVs = cvs` and `x.blake3Input.rootOfCVs cvs = root`. Each CV in `cvs` can then
be checked once, and the root check folds `cvs` without recomputing any chunk.
-/

@[expose] public section

namespace Silmaril

open Crypto.Blake3

section
variable {P : Type} {width : Nat} [ByteView P width] [ChunkView P width]

/-- The BLAKE3 chunks of a list of pages, in stream order (`PagedBytes.blake3Chunks` before the
pages form a `PagedBytes`). -/
def chunksOfPages (pages : List P) : List Blake3Page :=
  pages.flatMap fun p => (List.range (ChunkView.count P)).map (ChunkView.chunk p)

/-- Every chunk holds zero bytes past the logical size: chunk `j` is below `2 ^ (8 · len j)`, where
`len j = min 1024 (size - 1024 j)` is its number of message bytes (`0` for a padding-only chunk). -/
def chunksPadded : Nat → List Blake3Page → Bool
  | _, [] => true
  | size, c :: cs => Nat.blt c.toNat (2 ^ (8 * min 1024 size)) && chunksPadded (size - 1024) cs

end

namespace Crypto.Blake3.Include

/-- The fold of the left-balanced tree with leaves `leaf offset, …, leaf (offset + n - 1)`
(`BinTree.balanced`), by structural recursion on `fuel`. It is enough when `n ≤ fuel + 1`. -/
def foldRange {β : Type} (leaf : Nat → β) (node : β → β → β) : Nat → Nat → Nat → β
  | 0, _, offset => leaf offset
  | fuel + 1, n, offset =>
    if 1 < n then
      node (foldRange leaf node fuel (BinTree.leftLeaves n) offset)
        (foldRange leaf node fuel (n - BinTree.leftLeaves n) (offset + BinTree.leftLeaves n))
    else leaf offset

/-- The left-balanced fold of a list, splitting with `take`/`drop` (enough fuel when
`cvs.length ≤ fuel + 1`). Each level walks the list once, so `n` leaves cost `O(n log n)` list
steps. Indexing with `getD` would cost `O(n²)`. -/
def foldList (node : O256 → O256 → O256) : Nat → List O256 → O256
  | 0, cvs => cvs.headD 0
  | fuel + 1, cvs =>
    if 1 < cvs.length then
      node (foldList node fuel (cvs.take (BinTree.leftLeaves cvs.length)))
        (foldList node fuel (cvs.drop (BinTree.leftLeaves cvs.length)))
    else cvs.headD 0

end Crypto.Blake3.Include

namespace Crypto.Blake3.PagedInput

open Swar

/-- Chaining values of the chunks `pages`, numbered from `first + j`, with `size` message bytes
left. -/
def cvsFrom (first : Nat) : Nat → Nat → List Blake3Page → List O256
  | _, _, [] => []
  | j, size, p :: ps => PageChunk.cvSwar ⟨first + j, p, min 1024 size⟩ :: cvsFrom first (j + 1) (size - 1024) ps

/-- The (non-root) chaining values of the input's chunks, in order. With no pages, this is the one
empty chunk. -/
def chunkCVs (x : PagedInput) : List O256 :=
  match x.pages with
  | [] => [(x.chunkAt 0).cvSwar]
  | p :: ps => cvsFrom x.first 0 x.size (p :: ps)

/-- The root output from the chunk chaining values `cvs` (`hashSwar_of_cvs`). -/
def rootOfCVs (x : PagedInput) (cvs : List O256) : O256 :=
  let n := x.chunkCount
  if 1 < n then
    BitVec.ofNat 256 (parentNat true
      (Include.foldList parentCVSwar n (cvs.take (BinTree.leftLeaves n))).toNat
      (Include.foldList parentCVSwar n (cvs.drop (BinTree.leftLeaves n))).toNat)
  else BitVec.ofNat 256 ((x.chunkAt 0).outputNat true)

end Crypto.Blake3.PagedInput

end Silmaril

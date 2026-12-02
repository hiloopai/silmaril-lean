module

public import Silmaril.Crypto.Blake3.Page.Defs
public import Silmaril.Crypto.Blake3.Swar.Defs

/-! # Paged BLAKE3 on packed values (SWAR backend)

These are the page views of `Silmaril.Crypto.Blake3.Page` with every compression done by
`Swar.compressNat`, the packed-`Nat` compression of `Silmaril.Crypto.Blake3.Swar`. Chaining values
stay packed (`Nat`, word `i` at bits `[32 i, 32 i + 32)`) from the page to the root. No `Vector`,
`Input` or byte list is built.

* `stepsNat`: `k` non-final 64-byte blocks of a little-endian number. These are the non-final steps
  of `Swar.chunkChainNat`.
* `pageOutputNat`: a full `Blake3Page` from its two sectors in stream order. Blocks `0 … 7` are
  the steps over `first.val`, and blocks `8 … 15` are `chunkChainNat` over `second.val`.
* `PageChunk.outputNat`: a full page as above. A partial page with logical length `len < 1024` is
  `Swar.chunkOutputNat` on the page's number, which reads only the low `len` bytes.
* `pageTreeRootSwar`, `pageTreeCVSwar`, `PagedInput.hashSwar`: the root stage and the CV fold over a
  page-chunk tree, with `Swar.parentNat` at the nodes.

`Silmaril.Crypto.Blake3.Page.Swar.Thms` proves every one equal to the specification (`compress32`)
for every input.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3

open Silmaril

namespace Swar

/-- `k` non-final 64-byte blocks of `val` (block `0` is the low 512 bits), compressed in sequence
from the packed chaining value `cv`. -/
def stepsNat (chunk : Nat) : Nat → Bool → Nat → Nat → Nat
  | 0, _, cv, _ => cv
  | k + 1, first, cv, val =>
    stepsNat chunk k false (compressNat cv (Nat.mod val (2 ^ 512)) chunk 64 (if first then 1 else 0))
      (Nat.shiftRight val 512)

/-- A full page's packed chaining value (`root = false`) or root output (`root = true`) as chunk
`chunk`, read from the two sectors in stream order. -/
def pageOutputNat (root : Bool) (chunk : Nat) (page : Blake3Page) : Nat :=
  chunkChainNat root chunk 7 false (stepsNat chunk 8 true ivNat page.first.val) 512 page.second.val

/-- A full page's chaining value as an `O256`. -/
def pageCVSwar (chunk : Nat) (page : Blake3Page) : O256 := BitVec.ofNat 256 (pageOutputNat false chunk page)

end Swar

open Swar

/-- A page chunk's packed output: the two-sector path for a full page, `chunkOutputNat` on the
page's number for a partial one. -/
def PageChunk.outputNat (root : Bool) (c : PageChunk) : Nat :=
  if 1024 ≤ c.len then pageOutputNat root c.index c.page else chunkOutputNat root c.index c.len c.page.toNat

/-- A page chunk's chaining value as an `O256`. -/
def PageChunk.cvSwar (c : PageChunk) : O256 := BitVec.ofNat 256 (c.outputNat false)

/-- The chaining value of a tree of page chunks. -/
def pageTreeCVSwar (tree : BinTree PageChunk) : O256 := tree.fold PageChunk.cvSwar parentCVSwar

/-- The root output of a tree of page chunks. -/
def pageTreeRootSwar (tree : BinTree PageChunk) : O256 :=
  tree.foldRoot (fun c => BitVec.ofNat 256 (c.outputNat true))
    (fun left right => BitVec.ofNat 256 (parentNat true left.toNat right.toNat))
    PageChunk.cvSwar parentCVSwar

/-- The 32-byte digest of a paged input. -/
def PagedInput.hashSwar (x : PagedInput) : Bytes := digestBytes (pageTreeRootSwar x.tree).toCV

/-- The chaining value of a paged subtree. -/
def PagedInput.cvSwar (x : PagedInput) : O256 := pageTreeCVSwar x.tree

end Silmaril.Crypto.Blake3

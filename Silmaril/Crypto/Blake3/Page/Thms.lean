module

public import Silmaril.Crypto.Blake3.Page.Defs
public import Silmaril.Crypto.Blake3.Fold.Thms
public import Silmaril.Prelude.Sector.Page.Thms
public import Silmaril.Prelude.Bytes.Digits.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Basic

/-! # BLAKE3 over pages: agreement with the specification

Every theorem holds for **every** compression function `compress : Input → CV`. Nothing about
`compress32` is used. A faster backend `fast` with `fast = compress32` (or `∀ i, fast i =
compress32 i`) therefore inherits all of them by substitution. This module does not change
compression.

**Chunks from numbers.** `chunkOutput_unpack`: the spec chunk output of the low `len` bytes of a
number `m` is `numChunkOutput … len m`, for every `len` and `m`. `pageOutput_eq`: a full page read
from its two sectors in stream order is the spec chunk output of its 1024 bytes, both as a chaining
value and with ROOT. `prefixOutput_eq`: the same for the first `len ≤ 1024` bytes of a page.
`PageChunk.output_eq` / `PageChunk.cv_eq` cover both cases.

**Trees.** For *any* tree of page chunks, `pageTreeRoot` and `pageTreeCV` are the spec's
`rootOutput` and CV fold of the mapped chunk tree (`pageTreeRoot_eq`, `pageTreeCV_eq`). This needs
no shape assumption, because the leaves agree pointwise. For a valid `PagedInput`, the tree is
`chunkTree 1024 first bytes` (`PagedInput.tree_map_toChunk`), so:

* `PagedInput.hash_eq_hashFold`: the paged digest is `hashFold` of the message bytes (`first = 0`).
* `PagedInput.hash?_eq`: the existing executable `hash?` returns it.
* `PagedInput.eval_cv`: a paged subtree starting at chunk `first` evaluates, in the relational
  specification, to `PagedInput.cv`.
* `hash_of_lbTree`: any `LBTree` of page chunks whose chunks are the input's chunks hashes to
  `hashFold`.

**Supported inputs.** Empty (`PagedInput.hash_nil`: one empty ROOT chunk); one chunk (a full or
partial page: its ROOT output, `PagedInput.hash_of_le`); more chunks with any count, power of two
or not, with or without a partial last page. **Short tails** are explicit. `ofPagesTail` keeps the
tail's length, and its message is exactly `pages ++ tail` (`PagedInput.bytes_ofPagesTail`). Reading
the tail page as a whole page instead appends `1024 - tail.length` zero *message* bytes
(`PagedInput.toListLE_tailPage`), which is a different input (see the kernel examples in
`Silmaril.Crypto.Blake3.Page.Tests`).
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Crypto.Blake3

open Silmaril

/-! ## Blocks and chunks from numbers -/

/-- `paddedBlock` of the low `len` bytes of `m` is the block of `m` masked to `len` bytes. -/
theorem paddedBlock_unpack (len m : Nat) :
    paddedBlock (KBytes.unpack len m) = blockOfNat (m % 256 ^ len) :=
  Proofs.Crypto.Blake3.Page.paddedBlock_unpack len m

/-- `blockOfNat` reads only the low 512 bits. -/
theorem blockOfNat_mod (m : Nat) : blockOfNat (m % 256 ^ 64) = blockOfNat m :=
  Proofs.Crypto.Blake3.Page.blockOfNat_mod m

theorem getElem_blockOfNat (m j : Nat) (h : j < 16) : (blockOfNat m)[j] = wordAt m j :=
  Proofs.Crypto.Blake3.Page.getElem_blockOfNat m j h

theorem chunkInput_eq_wordsInput (root first last : Bool) (chunk : Nat) (cv : CV) (bytes : Bytes) :
    chunkInput root first last chunk cv bytes =
      wordsInput root first last chunk cv (paddedBlock bytes) bytes.length := rfl

section Compress

variable (compress : Input → CV)

/-- `numChain` is `chunkChain` on the low `len` bytes of `m`, given at least `64 * more` bytes. -/
theorem chunkChain_unpack (root : Bool) (chunk more : Nat) (first : Bool) (cv : CV) (len m : Nat)
    (enough : 64 * more ≤ len) :
    chunkChain compress root chunk more first cv (KBytes.unpack len m) =
      numChain compress root chunk more first cv len m :=
  Proofs.Crypto.Blake3.Page.chunkChain_unpack compress root chunk more first cv len m enough

/-- The chunk of the low `len` bytes of `m`, for every `len` and `m`. -/
theorem chunkOutput_unpack (root : Bool) (chunk len m : Nat) :
    chunkOutput compress root ⟨chunk, KBytes.unpack len m⟩ = numChunkOutput compress root chunk len m :=
  Proofs.Crypto.Blake3.Page.chunkOutput_unpack compress root chunk len m

/-- **Page → output.** Blocks `0 … 7` from the first sector and `8 … 15` from the second give the
spec output of the page's 1024 bytes (`root = false`: chaining value; `root = true`: ROOT output
with counter 0 on the last block). -/
theorem pageOutput_eq (root : Bool) (chunk : Nat) (page : Blake3Page) :
    pageOutput compress root chunk page = chunkOutput compress root ⟨chunk, page.toListLE⟩ :=
  Proofs.Crypto.Blake3.Page.pageOutput_eq compress root chunk page

/-- **Page → O256 CV.** -/
theorem pageCV_eq (chunk : Nat) (page : Blake3Page) :
    pageCV compress chunk page = chunkCV compress ⟨chunk, page.toListLE⟩ := by
  rw [pageCV, pageOutput_eq]; rfl

/-- A partial page: the first `len ≤ 1024` bytes, read from the page's number. -/
theorem prefixOutput_eq (root : Bool) (chunk : Nat) {len : Nat} (le : len ≤ 1024) (page : Blake3Page) :
    numChunkOutput compress root chunk len page.toNat =
      chunkOutput compress root ⟨chunk, page.toListLE.take len⟩ :=
  Proofs.Crypto.Blake3.Page.prefixOutput_eq compress root chunk le page

theorem PageChunk.output_eq (root : Bool) (c : PageChunk) :
    c.output compress root = chunkOutput compress root c.toChunk :=
  Proofs.Crypto.Blake3.Page.output_eq compress root c

theorem PageChunk.cv_eq (c : PageChunk) : c.cv compress = chunkCV compress c.toChunk :=
  Proofs.Crypto.Blake3.Page.cv_eq compress c

end Compress

/-- A chunk of at most 1024 bytes is the low `len` base-256 digits of its page's number. -/
theorem PageChunk.bytes_eq_unpack (c : PageChunk) (short : c.len ≤ 1024) :
    c.bytes = KBytes.unpack c.len c.page.toNat :=
  Proofs.Crypto.Blake3.Page.take_toListLE short c.page

/-- A chunk of at least 1024 bytes is the whole page. -/
theorem PageChunk.bytes_of_full (c : PageChunk) (full : 1024 ≤ c.len) : c.bytes = c.page.toListLE :=
  List.take_of_length_le (by rwa [Blake3Page.length_toListLE])

section Compress

variable (compress : Input → CV)

/-! ## Trees of page chunks (any shape) -/

theorem pageTreeRoot_eq (tree : BinTree PageChunk) :
    pageTreeRoot compress tree = rootOutput compress (tree.map PageChunk.toChunk) :=
  Proofs.Crypto.Blake3.Page.pageTreeRoot_eq compress tree

theorem pageTreeCV_eq (tree : BinTree PageChunk) :
    pageTreeCV compress tree = cvFold (parentCV compress) ((tree.map PageChunk.toChunk).map (chunkCV compress)) := by
  rw [Proofs.Crypto.Blake3.Page.pageTreeCV_eq, cvFold_map]

/-- A left-balanced `LBTree` of page chunks whose chunks are those of `bytes` hashes to
`hashFold compress bytes`. -/
theorem hash_of_lbTree {n : Nat} (tree : LBTree PageChunk n) (bytes : Bytes)
    (same : tree.leaves.map PageChunk.toChunk = (chunkTree 1024 0 bytes).leaves) :
    digestBytes (pageTreeRoot compress tree.toBinTree) = hashFold compress bytes := by
  rw [pageTreeRoot_eq, eq_chunkTree_of_leftBalanced 1024 0 bytes
    ((BinTree.leftBalanced_map _ _).mpr (LBTree.leftBalanced_toBinTree tree))
    ((BinTree.leaves_map _ _).trans same)]; rfl

end Compress

/-! ## Inputs as lists of pages -/

namespace PagedInput

theorem length_bytes {x : PagedInput} (valid : x.Valid) : x.bytes.length = x.size :=
  Proofs.Crypto.Blake3.Page.length_bytes valid

/-- Chunk `i` holds the message bytes `[1024 i, 1024 i + 1024)`. -/
theorem bytes_chunkAt {x : PagedInput} (valid : x.Valid) (i : Nat) :
    (x.chunkAt i).bytes = (x.bytes.drop (1024 * i)).take 1024 :=
  Proofs.Crypto.Blake3.Page.chunk_bytes valid i

/-- The page-chunk tree is the spec's chunk tree of the message. -/
theorem tree_map_toChunk {x : PagedInput} (valid : x.Valid) :
    x.tree.map PageChunk.toChunk = chunkTree 1024 x.first x.bytes :=
  Proofs.Crypto.Blake3.Page.tree_map_toChunk valid

theorem toBinTree_lbTree (x : PagedInput) : x.lbTree.toBinTree = x.tree :=
  LBTree.toBinTree_ofFn _ _ _ _

theorem forget_aTree (x : PagedInput) : x.aTree.forget = x.tree := BinTree.forget_annotate _ _ _

theorem measured_aTree (x : PagedInput) :
    x.aTree.Measured (fun c => ChunkSpan.ofChunk c.toChunk) ChunkSpan.join :=
  BinTree.measured_annotate _ _ _

theorem tree_leftBalanced (x : PagedInput) : x.tree.LeftBalanced := BinTree.leftBalanced_balanced _ _ _

section Compress

variable (compress : Input → CV)

/-- **Root hashing.** The paged digest is `hashFold` of the message bytes. -/
theorem hash_eq_hashFold {x : PagedInput} (valid : x.Valid) (zero : x.first = 0) :
    x.hash compress = hashFold compress x.bytes := by
  unfold hash rootOutput hashFold
  rw [pageTreeRoot_eq, tree_map_toChunk valid, zero]

/-- The existing executable `hash?` returns the paged digest. -/
theorem hash?_eq {x : PagedInput} (valid : x.Valid) (zero : x.first = 0) (small : validSize x.size) :
    hash? (some ∘ compress) x.bytes = some (x.hash compress) := by
  rw [hash_eq_hashFold compress valid zero]
  exact Blake3.hash_eq_hashFold compress x.bytes (by rw [length_bytes valid]; exact small)

/-- The paged digest satisfies the relational `Root` specification. -/
theorem root_hash {x : PagedInput} (valid : x.Valid) (zero : x.first = 0) (small : validSize x.size) :
    Root (Compression.graph (some ∘ compress)) x.size (x.hash compress)
      (disclose (geometry 0 x.size) x.bytes) := by
  have := root_hashFold compress x.bytes (by rw [length_bytes valid]; exact small)
  rwa [length_bytes valid, ← hash_eq_hashFold compress valid zero] at this

/-- A paged subtree starting at chunk `first` evaluates (non-root) to `PagedInput.cv`. -/
theorem eval_cv {x : PagedInput} (valid : x.Valid) (small : validSize (x.first + x.size)) :
    eval? (some ∘ compress) false (geometry x.first x.size) (disclose (geometry x.first x.size) x.bytes) =
      some (x.cv compress).toCV := by
  have := eval_geometry_cv compress x.first x.bytes (by rw [length_bytes valid]; exact small)
  rwa [length_bytes valid, ← tree_map_toChunk valid, ← pageTreeCV_eq] at this

/-- One chunk (at most 1024 bytes, including the empty input): the digest is the ROOT output of
chunk `0`. -/
theorem hash_of_le {x : PagedInput} (valid : x.Valid) (zero : x.first = 0) (small : x.size ≤ 1024) :
    x.hash compress = digestBytes (chunkOutput compress true ⟨0, x.bytes⟩) := by
  rw [hash_eq_hashFold compress valid zero, hashFold_of_le compress (by rw [length_bytes valid]; exact small)]

/-- The empty input (no pages) is one empty chunk: a single compression with flags
`CHUNK_START | CHUNK_END | ROOT = 11`. -/
theorem hash_nil : (⟨0, [], 0⟩ : PagedInput).hash compress =
    digestBytes (compress ⟨iv, paddedBlock [], 0, 0, 11⟩) := by
  rw [hash_eq_hashFold compress (by decide) rfl]; exact hashFold_nil compress

end Compress

/-! ## Whole pages and explicit short tails -/

theorem valid_ofPages (first : Nat) (pages : List Blake3Page) : (ofPages first pages).Valid := by
  show pages.length = (1024 * pages.length + 1023) / 1024; omega

theorem bytes_ofPages (first : Nat) (pages : List Blake3Page) :
    (ofPages first pages).bytes = pages.flatMap Blake3Page.toListLE := by
  have := Proofs.Crypto.Blake3.Page.bytes_ofPagesTail first pages (tail := []) (by decide)
  simpa [ofPagesTail, ofPages] using this

/-- An explicit tail of at most 1024 bytes: the message is exactly the pages, then the tail. -/
theorem bytes_ofPagesTail (first : Nat) (pages : List Blake3Page) {tail : Bytes} (short : tail.length ≤ 1024) :
    (ofPagesTail first pages tail).bytes = pages.flatMap Blake3Page.toListLE ++ tail :=
  Proofs.Crypto.Blake3.Page.bytes_ofPagesTail first pages short

theorem valid_ofPagesTail (first : Nat) (pages : List Blake3Page) {tail : Bytes} (short : tail.length ≤ 1024) :
    (ofPagesTail first pages tail).Valid :=
  Proofs.Crypto.Blake3.Page.valid_ofPagesTail first pages short

/-- The tail page read as a whole page is the tail followed by `1024 - tail.length` zero bytes.
Hashing it as a full page would hash those zeros as message bytes. `ofPagesTail` does not do this. -/
theorem toListLE_tailPage {tail : Bytes} (short : tail.length ≤ 1024) :
    (tailPage tail).toListLE = tail ++ List.replicate (1024 - tail.length) 0 :=
  Proofs.Crypto.Blake3.Page.toListLE_tailPage short

/-- **Pages and a tail.** Their digest is `hashFold` of `pages ++ tail`. -/
theorem hash_ofPagesTail (compress : Input → CV) (pages : List Blake3Page) {tail : Bytes}
    (short : tail.length ≤ 1024) :
    (ofPagesTail 0 pages tail).hash compress = hashFold compress (pages.flatMap Blake3Page.toListLE ++ tail) := by
  rw [hash_eq_hashFold compress (valid_ofPagesTail 0 pages short) rfl, bytes_ofPagesTail 0 pages short]

/-- **Whole pages.** Their digest is `hashFold` of the pages' bytes. -/
theorem hash_ofPages (compress : Input → CV) (pages : List Blake3Page) :
    (ofPages 0 pages).hash compress = hashFold compress (pages.flatMap Blake3Page.toListLE) := by
  rw [hash_eq_hashFold compress (valid_ofPages 0 pages) rfl, bytes_ofPages]

end PagedInput

/-! ## Backends: proof by substitution -/

/-- A compression backend proved pointwise equal to the specification `compress32` hashes paged
inputs to the specification's `hash?`. -/
theorem PagedInput.hash?_of_backend {fast : Input → CV} (agree : ∀ input, fast input = compress32 input)
    {x : PagedInput} (valid : x.Valid) (zero : x.first = 0) (small : validSize x.size) :
    hash? (some ∘ compress32) x.bytes = some (x.hash fast) := by
  rw [show fast = compress32 from funext agree]
  exact PagedInput.hash?_eq compress32 valid zero small

end Silmaril.Crypto.Blake3

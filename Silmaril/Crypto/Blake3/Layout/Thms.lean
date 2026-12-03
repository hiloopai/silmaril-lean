module

public import Silmaril.Crypto.Blake3.Layout.Defs
public import Silmaril.Crypto.Blake3.Page.Paged.Thms
public import Silmaril.Crypto.Blake3.Wide.Thms
import Silmaril.Proofs.Crypto.Blake3.Layout.Paged
import Silmaril.Proofs.Crypto.Blake3.Layout.Wide
import Silmaril.Proofs.Crypto.Blake3.Layout.Build
import Silmaril.Proofs.Crypto.Blake3.Layout.Half

/-! # BLAKE3 over physical page layouts: theorems

For every input, with axioms `propext`, `Classical.choice` and `Quot.sound` only:

* `hash_eq_hashFold`: a file of pages of `2 ^ g` chunks (4 KiB pages: `g = 2`; 1 KiB: `g = 0`)
  hashes to `hashFold compress32 x.toBytes`, the BLAKE3 digest of exactly its `size` bytes. The
  proof goes through the existing paged digest `PagedBytes.blake3HashSwar`
  (`Silmaril.Crypto.Blake3.Page.Paged`), so the chunk order, counters, ROOT flag, the partial
  last chunk, a partial last page and the empty file are the specification's.
* `halfHash_eq_hashFold`: the same for 512-byte pages, two per chunk.
* `ofPageTree`: a page tree whose last page passes `lastPadded` (one number comparison) is a
  `PagedBytes`; bytes past the size are zero (`PagedBytes.zero_suffix`).

**Staged certificates.** A generator can certify the chaining value of each group of pages in
its own module and combine them without re-reading any page:

* `treeOutput_node`: a node's output is the parent of its children's outputs; the right child
  starts `leftLeaves n` pages later. Its premises are the children's certificates.
* `treeOutput_wide`: a group of `2 ^ q` full pages (all bytes inside the message) is one wide
  batch, `Wide.tree false (q + g) (2 ^ g * first) (chunkVals g t)`: sixteen dependent wide block
  compressions and `q + g` wide parent levels (`Silmaril.Crypto.Blake3.Wide`).
* `halfOutput_node`, `halfOutput_wide`: the same for 512-byte pages; a node of more than two
  sectors is a parent, and `2 ^ (q + 1)` full sectors are a wide batch of `2 ^ q` chunks.
* `hashFold_of_output`, `halfHashFold_of_output`: the root output, then 32 bytes, give the
  digest statement.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Crypto.Blake3.Layout

/-- Bytes past `size` are zero when the last page passes `lastPadded`. -/
theorem zero_suffix_of_lastPadded {h size : Nat} (pt : PageTree (PackedLog h) (pageCount (2 ^ h) size))
    (padded : lastPadded size pt = true) :
    (pt.toList.flatMap ByteView.bytes).drop size = List.replicate (2 ^ h * pageCount (2 ^ h) size - size) 0 :=
  Proofs.Crypto.Blake3.Layout.zero_suffix_of_lastPadded pt padded

/-- A page tree with `⌈size / 2 ^ h⌉` pages whose last page holds no byte past `size`. -/
def ofPageTree {h : Nat} (size : Nat) (pt : PageTree (PackedLog h) (pageCount (2 ^ h) size))
    (padded : lastPadded size pt = true) : PagedBytes (PackedLog h) :=
  ⟨size, pt, zero_suffix_of_lastPadded pt padded⟩

/-- **The digest of a file of `2 ^ g`-chunk pages is the specification's.** -/
theorem hash_eq_hashFold (g : Nat) (x : PagedBytes (PackedLog (g + 10))) :
    hash g x = hashFold compress32 x.toBytes :=
  Proofs.Crypto.Blake3.Layout.hash_eq_hashFold g x

/-- From a certified root output to the digest statement. -/
theorem hashFold_of_output (g : Nat) (x : PagedBytes (PackedLog (g + 10))) {r : Nat}
    (hr : pagesOutput g x.size x.pages = r) {d : Bytes} (hd : KBytes.unpack 32 r = d) :
    hashFold compress32 x.toBytes = d := by
  rw [← hash_eq_hashFold, hash, hr, hd]

/-- **Composition.** A node's output from its children's certified outputs. -/
theorem treeOutput_node (root : Bool) (g size n o o' a b : Nat) (many : 1 < n)
    (l : LBTree (PackedLog (g + 10)) (BinTree.leftLeaves n))
    (r : LBTree (PackedLog (g + 10)) (n - BinTree.leftLeaves n))
    (ho : o + BinTree.leftLeaves n = o') (hl : treeOutput false g size l o = a)
    (hr : treeOutput false g size r o' = b) :
    treeOutput root g size (.node many l r) o = Swar.parentNat root a b := by
  rw [treeOutput, hl, ho, hr]

/-- **Wide batch.** `2 ^ q` full pages of `2 ^ g` chunks, as one wide computation. -/
theorem treeOutput_wide (g size q : Nat) (t : LBTree (PackedLog (g + 10)) (2 ^ q)) (o : Nat)
    (full : 1024 * (2 ^ g * (o + 2 ^ q)) ≤ size) :
    treeOutput false g size t o = Wide.tree false (q + g) (2 ^ g * o) (chunkVals g t) :=
  Proofs.Crypto.Blake3.Layout.treeOutput_wide g size q t o full

/-! ## 512-byte pages -/

/-- **The digest of a file of 512-byte pages is the specification's.** -/
theorem halfHash_eq_hashFold (x : PagedBytes (PackedLog 9)) :
    halfHash x = hashFold compress32 x.toBytes :=
  Proofs.Crypto.Blake3.Layout.halfHash_eq_hashFold x

theorem halfHashFold_of_output (x : PagedBytes (PackedLog 9)) {r : Nat}
    (hr : halfPagesOutput x.size x.pages = r) {d : Bytes} (hd : KBytes.unpack 32 r = d) :
    hashFold compress32 x.toBytes = d := by
  rw [← halfHash_eq_hashFold, halfHash, hr, hd]

/-- **Composition** for 512-byte pages: a node of more than two sectors is a parent. -/
theorem halfOutput_node (root : Bool) (size n o o' a b : Nat) (many : 1 < n) (h2 : n ≠ 2)
    (l : LBTree (PackedLog 9) (BinTree.leftLeaves n))
    (r : LBTree (PackedLog 9) (n - BinTree.leftLeaves n))
    (ho : o + BinTree.leftLeaves n = o') (hl : halfOutput false size l o = a)
    (hr : halfOutput false size r o' = b) :
    halfOutput root size (.node many l r) o = Swar.parentNat root a b := by
  subst ho; simp only [halfOutput, h2, ite_false, hl, hr]

/-- **Wide batch** for 512-byte pages: `2 ^ (q + 1)` full sectors from an even sector. -/
theorem halfOutput_wide (size q : Nat) (t : LBTree (PackedLog 9) (2 ^ (q + 1))) (o : Nat)
    (even : o % 2 = 0) (full : 512 * (o + 2 ^ (q + 1)) ≤ size) :
    halfOutput false size t o = Wide.tree false q (o / 2) (halfChunkVals t) :=
  Proofs.Crypto.Blake3.Layout.halfOutput_wide size q t o even full

end Silmaril.Crypto.Blake3.Layout

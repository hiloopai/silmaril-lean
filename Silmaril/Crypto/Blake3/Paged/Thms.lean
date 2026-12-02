module

public import Silmaril.Crypto.Blake3.Paged.Defs
public import Silmaril.Crypto.Blake3.Swar.Thms
public import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Crypto.Blake3.Paged

/-! # BLAKE3 over zero-padded pages: theorems

These hold for every logical length and page list. The proofs are in
`Silmaril.Proofs.Crypto.Blake3.Paged`. The only hypothesis is that the pages cover `len`
(`len ≤ 4096 * pages.length`, implied by `padded`).

* `chunkAt_bytes`: chunk `j` of the logical bytes is the low `chunkLen len j` digits of
  `chunkVal pages j`. That is sub-chunk `j % 4` of page `j / 4`, cut at the logical length.
* `leafCV_eq`: `leafCV` is the specification chaining value `chunkCV compress32` of that chunk.
* `hashFold_eq_rootOf`: the hash of the logical bytes is the root stage `rootOf` over `leafCV`.
* `hashFold_of_cvs` / `hash_of_cvs`: the form `blake3_pages_def` uses. A list `cvs` of chaining
  values is proved element-wise equal to the `leafCV`s, then `rootOfList` folds `cvs`
  (`rootOfList_eq`: it is `rootOf`).
  The kernel never recomputes a chunk inside the root stage.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3.Paged

open Silmaril.Crypto.Blake3.Swar

theorem le_of_padded {len : Nat} {pages : List Nat} (h : padded len pages = true) :
    len ≤ 4096 * pages.length :=
  Proofs.Crypto.Blake3.Paged.le_of_padded h

theorem length_bytes {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) :
    (bytes len pages).length = len :=
  Proofs.Crypto.Blake3.Paged.length_bytes hL

theorem toList_tree (len : Nat) (pages : List Nat) : (tree len pages).toList = bytes len pages :=
  KBytes.toList_ofChunks 4096 len pages

theorem wf_tree (len : Nat) (pages : List Nat) : (tree len pages).wf = true :=
  KBytes.wf_ofChunks 4096 len pages

theorem chunkAt_bytes {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) (j : Nat) :
    chunkAt 1024 0 (bytes len pages) j = ⟨j, KBytes.unpack (chunkLen len j) (chunkVal pages j)⟩ :=
  Proofs.Crypto.Blake3.Paged.chunkAt_bytes hL j

/-- A chunk's named chaining value is the specification's. -/
theorem leafCV_eq {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) (j : Nat) :
    leafCV len pages j = chunkCV compress32 (chunkAt 1024 0 (bytes len pages) j) :=
  Proofs.Crypto.Blake3.Paged.leafCV_eq hL j

theorem hashFold_eq_rootOf {len : Nat} {pages : List Nat} (hL : len ≤ 4096 * pages.length) :
    hashFold compress32 (bytes len pages) = digestBytes (rootOf len pages (leafCV len pages)).toCV :=
  Proofs.Crypto.Blake3.Paged.hashFold_eq_rootOf hL

/-- The list fold computes `rootOf`. -/
theorem rootOfList_eq {len : Nat} {pages : List Nat} {cvs : List O256}
    (h : (List.range (chunkCount 1024 len)).map (leafCV len pages) = cvs) :
    rootOfList len pages cvs = rootOf len pages (leafCV len pages) :=
  Proofs.Crypto.Blake3.Paged.rootOfList_eq h

/-- The emission boundary: chaining values proved per chunk, and a root evaluated over them. -/
theorem hashFold_of_cvs {len : Nat} {pages : List Nat} {cvs : List O256} {root : O256}
    (hpad : padded len pages = true)
    (hcvs : (List.range (chunkCount 1024 len)).map (leafCV len pages) = cvs)
    (hroot : rootOfList len pages cvs = root) :
    hashFold compress32 (bytes len pages) = digestBytes root.toCV := by
  rw [hashFold_eq_rootOf (le_of_padded hpad), ← rootOfList_eq hcvs, hroot]

/-- The same against the relational specification `hash?`. -/
theorem hash_of_cvs {len : Nat} {pages : List Nat} {cvs : List O256} {root : O256}
    (hpad : padded len pages = true) (valid : validSize len)
    (hcvs : (List.range (chunkCount 1024 len)).map (leafCV len pages) = cvs)
    (hroot : rootOfList len pages cvs = root) :
    hash? (some ∘ compress32) (bytes len pages) = some (digestBytes root.toCV) := by
  rw [hash_compress32 _ (by rwa [length_bytes (le_of_padded hpad)]), hashFold_of_cvs hpad hcvs hroot]

end Silmaril.Crypto.Blake3.Paged

module

public import Silmaril.Crypto.Blake3.Page.Include.Defs
public import Silmaril.Crypto.Blake3.Page.Paged.Thms
public import Silmaril.Crypto.Blake3.Page.Swar.Thms
public import Silmaril.Prelude.Paged.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Include

/-! # Emission boundary for files as `PagedBytes`: theorems

These hold for every page type with a lawful `ByteView` and a `ChunkView`, and for every input.
Proofs are in `Silmaril.Proofs.Crypto.Blake3.Page.Include`.

* `zero_suffix_of_chunksPadded`, `PagedBytes.ofChunkPages`: pages whose chunk numbers pass
  `chunksPadded` form a `PagedBytes`. The zero padding comes from number comparisons.
* `PagedInput.chunkCVs_eq`: `chunkCVs` lists the chunk chaining values `(x.chunkAt j).cvSwar`.
* `PagedInput.hashSwar_of_cvs`: the paged digest (`PagedInput.hashSwar`, proved equal to the
  specification in `Silmaril.Crypto.Blake3.Page.Swar.Thms`) is the root output `rootOfCVs` folds
  from the chunk chaining values.
* `PagedBytes.blake3HashSwar_of_cvs`, `hashFold_of_cvs`, `hash_of_cvs`: the same for `PagedBytes`,
  through `PagedBytes.blake3HashSwar_eq` (`hashFold compress32 x.toBytes`) and `hash?`.
-/

@[expose] public section

namespace Silmaril

open Crypto.Blake3

section
variable {P : Type} {width : Nat} [ByteView P width] [ChunkView P width]

theorem zero_suffix_of_chunksPadded (size : Nat) (pages : PageTree P (pageCount width size))
    (h : chunksPadded size (chunksOfPages pages.toList) = true) :
    (pages.toList.flatMap ByteView.bytes).drop size =
      List.replicate (width * pageCount width size - size) 0 :=
  Proofs.Crypto.Blake3.Page.Include.zero_suffix_of_chunksPadded size pages h

/-- The paged bytes with logical size `size` and pages `pages`. They are zero-padded by `h`, a
check on chunk numbers that decodes no byte. -/
def PagedBytes.ofChunkPages (size : Nat) (pages : PageTree P (pageCount width size))
    (h : chunksPadded size (chunksOfPages pages.toList) = true) : PagedBytes P :=
  ⟨size, pages, zero_suffix_of_chunksPadded size pages h⟩

theorem PagedBytes.blake3Chunks_ofChunkPages (size : Nat) (pages : PageTree P (pageCount width size))
    (h : chunksPadded size (chunksOfPages pages.toList) = true) :
    (PagedBytes.ofChunkPages size pages h).blake3Chunks = chunksOfPages pages.toList := rfl

end

theorem PagedInput.chunkCVs_eq {x : PagedInput} (valid : x.Valid) :
    x.chunkCVs = (List.range x.chunkCount).map (fun j => (x.chunkAt j).cvSwar) :=
  Proofs.Crypto.Blake3.Page.Include.chunkCVs_eq valid

/-- The paged digest from chunk chaining values: the root check folds `cvs` only. -/
theorem PagedInput.hashSwar_of_cvs {x : PagedInput} {cvs : List O256} {root : O256} (valid : x.Valid)
    (hcvs : x.chunkCVs = cvs) (hroot : x.rootOfCVs cvs = root) :
    x.hashSwar = digestBytes root.toCV :=
  Proofs.Crypto.Blake3.Page.Include.hashSwar_of_cvs valid hcvs hroot

namespace PagedBytes

variable {P : Type} {width : Nat} [ByteView P width] [ChunkView P width]

theorem blake3HashSwar_of_cvs (x : PagedBytes P) {cvs : List O256} {root : O256}
    (hcvs : x.blake3Input.chunkCVs = cvs) (hroot : x.blake3Input.rootOfCVs cvs = root) :
    x.blake3HashSwar = digestBytes root.toCV :=
  PagedInput.hashSwar_of_cvs (blake3Input_valid x) hcvs hroot

/-- The emission boundary: the BLAKE3 digest of the message `x.toBytes`. -/
theorem hashFold_of_cvs (x : PagedBytes P) {cvs : List O256} {root : O256}
    (hcvs : x.blake3Input.chunkCVs = cvs) (hroot : x.blake3Input.rootOfCVs cvs = root) :
    hashFold compress32 x.toBytes = digestBytes root.toCV := by
  rw [← blake3HashSwar_eq, blake3HashSwar_of_cvs x hcvs hroot]

/-- The same against the relational specification `hash?`. -/
theorem hash_of_cvs (x : PagedBytes P) {cvs : List O256} {root : O256} (small : validSize x.size)
    (hcvs : x.blake3Input.chunkCVs = cvs) (hroot : x.blake3Input.rootOfCVs cvs = root) :
    hash? (some ∘ compress32) x.toBytes = some (digestBytes root.toCV) := by
  rw [hash?_blake3HashSwar x small, blake3HashSwar_of_cvs x hcvs hroot]

end PagedBytes

end Silmaril

module

public import Silmaril.Crypto.Blake3.Page.Paged.Defs
public import Silmaril.Crypto.Blake3.Page.Swar.Thms
public import Silmaril.Prelude.Paged.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Paged

/-! # BLAKE3 over paged bytes: the digest respects the logical length

These hold for every page type with a lawful `ByteView` and `ChunkView` and for every
`PagedBytes` value:

* `PagedBytes.blake3Input_valid`, `PagedBytes.bytes_blake3Input`: the paged BLAKE3 input is valid,
  and its message is exactly `toBytes`. Zero padding after `size` is not hashed.
* `PagedBytes.blake3HashSwar_eq`: the SWAR digest is `hashFold compress32 x.toBytes`.
  `PagedBytes.blake3Hash_eq` gives the same for any compression function.
* `PagedBytes.blake3HashSwar_ofBytes`: for every byte list `bs`, including the empty list and a
  partial last chunk or storage page, `(ofBytes bs).blake3HashSwar = hashFold compress32 bs`.
* `PagedBytes.hash?_blake3HashSwar`: the relational executable `hash?` agrees.
-/

@[expose] public section

namespace Silmaril.PagedBytes

open Silmaril.Crypto.Blake3

variable {P : Type} {width : Nat} [ByteView P width] [ChunkView P width]

theorem flatMap_blake3Chunks (x : PagedBytes P) : x.blake3Chunks.flatMap Blake3Page.toListLE = x.padded :=
  Proofs.Crypto.Blake3.Page.Paged.flatMap_blake3Chunks x

theorem blake3Input_valid (x : PagedBytes P) : x.blake3Input.Valid := Proofs.Crypto.Blake3.Page.Paged.valid x

/-- The paged BLAKE3 input's message is exactly `toBytes`. -/
theorem bytes_blake3Input (x : PagedBytes P) : x.blake3Input.bytes = x.toBytes :=
  Proofs.Crypto.Blake3.Page.Paged.bytes_blake3Input x

theorem blake3Hash_eq (compress : Input → CV) (x : PagedBytes P) :
    x.blake3Hash compress = hashFold compress x.toBytes := by
  rw [blake3Hash, PagedInput.hash_eq_hashFold compress (blake3Input_valid x) rfl, bytes_blake3Input]

/-- **The digest respects the logical length.** -/
theorem blake3HashSwar_eq (x : PagedBytes P) : x.blake3HashSwar = hashFold compress32 x.toBytes := by
  rw [blake3HashSwar, PagedInput.hashSwar_eq_hashFold (blake3Input_valid x) rfl, bytes_blake3Input]

/-- **Every byte list.** -/
theorem blake3HashSwar_ofBytes (bs : List UInt8) :
    (ofBytes bs : PagedBytes P).blake3HashSwar = hashFold compress32 bs := by
  rw [blake3HashSwar_eq, toBytes_ofBytes]

theorem hash?_blake3HashSwar (x : PagedBytes P) (small : validSize x.size) :
    hash? (some ∘ compress32) x.toBytes = some x.blake3HashSwar := by
  rw [blake3HashSwar_eq]
  exact hash_compress32 _ (by rw [length_toBytes]; exact small)

/-- The empty byte string (no pages) hashes to the BLAKE3 digest of the empty input. -/
theorem blake3HashSwar_empty : (empty : PagedBytes P).blake3HashSwar = hashFold compress32 [] :=
  blake3HashSwar_ofBytes []

end Silmaril.PagedBytes

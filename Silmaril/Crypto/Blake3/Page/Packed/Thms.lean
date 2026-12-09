module

public import Silmaril.Crypto.Blake3.Page.Packed.Defs
public import Silmaril.Crypto.Blake3.Page.Paged.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Packed

/-! # One number per chunk: theorems

* `blake3HashPacked_eq`: the direct hash (no lists; `compress1024` per full chunk) is the existing
  paged hash `blake3HashSwar` of the same `PagedBytes Packed8192`, for every input: partial last
  chunk, empty string, single chunk (ROOT output) and any number of chunks (left-balanced tree).
* `blake3HashPacked_eq_hashFold`, `blake3HashPacked_ofBytes`, `hash?_blake3HashPacked`: so it is the
  BLAKE3 digest of the message.
* `blake3HashPacked_toPackedChunks`: a two-sector-per-chunk paged string
  (`PagedBytes Blake3Page`) and its one-number-per-chunk form (`toPackedChunks`, same size and
  bytes) hash the same.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.PagedBytes

open Crypto.Blake3 Crypto.Blake3.PackedPage

/-- **The direct hash is the existing paged hash.** -/
theorem blake3HashPacked_eq (x : PagedBytes Packed8192) : x.blake3HashPacked = x.blake3HashSwar :=
  Proofs.Crypto.Blake3.Page.Packed.blake3HashPacked_eq x

/-- **The digest respects the logical length.** -/
theorem blake3HashPacked_eq_hashFold (x : PagedBytes Packed8192) :
    x.blake3HashPacked = hashFold compress32 x.toBytes := by
  rw [blake3HashPacked_eq, blake3HashSwar_eq]

/-- **Every byte list.** -/
theorem blake3HashPacked_ofBytes (bs : List UInt8) :
    (ofBytes bs : PagedBytes Packed8192).blake3HashPacked = hashFold compress32 bs := by
  rw [blake3HashPacked_eq, blake3HashSwar_ofBytes]

/-- The relational specification. -/
theorem hash?_blake3HashPacked (x : PagedBytes Packed8192) (small : validSize x.size) :
    hash? (some ∘ compress32) x.toBytes = some x.blake3HashPacked := by
  rw [blake3HashPacked_eq]; exact hash?_blake3HashSwar x small

/-- The empty string (no pages) is the BLAKE3 digest of the empty input. -/
theorem blake3HashPacked_empty : (empty : PagedBytes Packed8192).blake3HashPacked = hashFold compress32 [] := by
  rw [blake3HashPacked_eq, blake3HashSwar_empty]

/-- Converting two sectors per chunk to one number per chunk keeps the message. -/
theorem toBytes_toPackedChunks (x : PagedBytes Blake3Page) : x.toPackedChunks.toBytes = x.toBytes := by
  simp only [toBytes, padded, pageList, toPackedChunks]
  rw [PageTree.toList_map', List.flatMap_map]
  congr 2; funext p
  show (Blake3Page.toPacked p).toListLE = p.toListLE
  rw [Blake3Page.toListLE_eq_unpack,
    show PackedNat.toListLE p.toPacked = KBytes.unpack (8192 / 8) p.toPacked.val from rfl,
    Blake3Page.val_toPacked]

/-- **Relation to the two-sector-per-chunk path.** -/
theorem blake3HashPacked_toPackedChunks (x : PagedBytes Blake3Page) :
    x.toPackedChunks.blake3HashPacked = x.blake3HashSwar := by
  rw [blake3HashPacked_eq_hashFold, toBytes_toPackedChunks, blake3HashSwar_eq]

/-- Splitting each chunk into two sectors keeps the message. -/
theorem toBytes_toSectorChunks (x : PagedBytes Packed8192) : x.toSectorChunks.toBytes = x.toBytes := by
  simp only [toBytes, padded, pageList, toSectorChunks]
  rw [PageTree.toList_map', List.flatMap_map]
  exact congrArg (fun f => (x.pages.toList.flatMap f).take x.size) (funext PackedPage.toListLE_ofPacked)

/-- **Relation to the two-sector path, the other way:** the existing hash of the split chunks is
the direct hash. -/
theorem blake3HashSwar_toSectorChunks (x : PagedBytes Packed8192) :
    x.toSectorChunks.blake3HashSwar = x.blake3HashPacked := by
  rw [blake3HashSwar_eq, toBytes_toSectorChunks, blake3HashPacked_eq_hashFold]

/-- Concatenating then splitting each chunk is the identity. -/
theorem toSectorChunks_toPackedChunks (x : PagedBytes Blake3Page) : x.toPackedChunks.toSectorChunks = x :=
  toBytes_injective (by rw [toBytes_toSectorChunks, toBytes_toPackedChunks])

/-- Splitting then concatenating each chunk is the identity. -/
theorem toPackedChunks_toSectorChunks (x : PagedBytes Packed8192) : x.toSectorChunks.toPackedChunks = x :=
  toBytes_injective (by rw [toBytes_toPackedChunks, toBytes_toSectorChunks])

end Silmaril.PagedBytes

namespace Silmaril.Crypto.Blake3.PackedPage

/-! ## Short tails: only the logical bytes are hashed

A leaf of logical length `len ≤ 1024` hashes exactly the first `len` bytes of its number; the
padding above them is never hashed, whatever it holds. The whole-message form is
`PagedBytes.blake3HashPacked_eq_hashFold`: the digest is the spec on `x.toBytes`, the first
`x.size` bytes. -/

theorem leafOutput_spec (root : Bool) (index : Nat) {len : Nat} (h : len ≤ 1024) (v : Nat) :
    leafOutput root index len v =
      (CV.toO256 (chunkOutput compress32 root ⟨index, KBytes.unpack len v⟩)).toNat :=
  Proofs.Crypto.Blake3.Page.Packed.leafOutput_spec root index h v

/-- The padding's value does not matter. -/
theorem leafOutput_mod (root : Bool) (index : Nat) {len : Nat} (h : len ≤ 1024) (v : Nat) :
    leafOutput root index len (v % 256 ^ len) = leafOutput root index len v := by
  rw [leafOutput_spec root index h, leafOutput_spec root index h, Base256.unpack_mod_pow]

/-- A short tail `bs` stored zero-padded in one `Packed8192` (as `PagedBytes.ofBytes` stores
it: `ByteView.ofBytes (padTo 1024 bs)`) hashes as exactly `bs`. -/
theorem leafOutput_padTo (root : Bool) (index : Nat) (bs : List UInt8) (h : bs.length ≤ 1024) :
    leafOutput root index bs.length (PackedNat.ofListLEWrap (padTo 1024 bs) : Packed8192).val =
      (CV.toO256 (chunkOutput compress32 root ⟨index, bs⟩)).toNat := by
  rw [PackedNat.val_ofListLEWrap]
  exact Proofs.Crypto.Blake3.Page.Packed.leafOutput_padded root index bs h _

/-- The zero-padded tail's bytes are the tail, then zeros. -/
theorem toListLE_ofListLEWrap_padTo (bs : List UInt8) (h : bs.length ≤ 1024) :
    (PackedNat.ofListLEWrap (padTo 1024 bs) : Packed8192).toListLE =
      bs ++ List.replicate (1024 - bs.length) 0 :=
  ByteView.bytes_ofBytes (P := Packed8192) _ (by simp [padTo]; omega)

/-- A number below `2 ^ 4096` (a tail of at most 512 bytes) has a zero high sector. -/
theorem toSectors_snd_eq_zero {c : Packed8192} (h : c.val < 2 ^ 4096) : c.toSectors.2 = Sector.zero :=
  Proofs.Crypto.Blake3.Page.Packed.toSectors_snd_eq_zero h

end Silmaril.Crypto.Blake3.PackedPage

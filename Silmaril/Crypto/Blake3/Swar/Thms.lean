module

public import Silmaril.Crypto.Blake3.Swar.Defs
public import Silmaril.Crypto.Blake3.Fold.Thms
import Silmaril.Proofs.Crypto.Blake3.Swar.Tree

/-! # The SWAR compression is `compress32`, for every input

Proofs are in `Silmaril.Proofs.Crypto.Blake3.Swar` (`Lanes`: one lemma per lane operation;
`Round`: one SWAR round is one specification `round`; `Compress`: the seven rounds and the
boundary; `Tree`: parents, chunks and the chunk tree).

**Backend boundary.** `compressNat_eq_of_words` is the reusable statement: any packing of an
`Input` whose words agree with it (chaining value words `0..8`, block words `0..16`, counter
modulo `2 ^ 64`, block length and flags modulo `2 ^ 32`) is compressed by `compressNat` to the
packed `compress32 input`. `compressO256_blockWords` states the same for arbitrary `O256` and
`BitVec 512` arguments, and `compressSwar_eq` makes `compressSwar` a drop-in `compress`, so every
theorem of `Silmaril.Crypto.Blake3.Fold` holds for it.

**Chunks and parents.** `chunkOutputNat_unpack` covers a chunk held as a `KBytes` leaf
(`leaf n v`, bytes `unpack n v`), `chunkOutputNat_leVal` a byte list, and `parentCVSwar_eq` /
`chunkCVSwar_eq` replace the `O256` leaf and node functions of `cvFold`, `cvATree` and
`rootOutput`. `hash_hashSwar` is the end-to-end statement against the relational `hash?`.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3.Swar

open Silmaril.KBytes

/-- Raw packed boundary: agreeing words give the packed specification output. -/
theorem compressNat_eq_of_words (input : Input) {cv block counter blockLen flags : Nat}
    (hcv : ∀ (i : Nat) (h : i < 8), word cv i = input.cv[i].toNat)
    (hb : ∀ (i : Nat) (h : i < 16), word block i = input.block[i].toNat)
    (hc : counter % 2 ^ 64 = input.counter.toNat) (hl : blockLen % 2 ^ 32 = input.blockLen.toNat)
    (hf : flags % 2 ^ 32 = input.flags.toNat) :
    compressNat cv block counter blockLen flags = (CV.toO256 (compress32 input)).toNat :=
  Proofs.Crypto.Blake3.Swar.compressNat_eq_of_words input hcv hb hc hl hf

theorem compressNat_eq (input : Input) :
    compressNat (CV.toO256 input.cv).toNat (blockBits input.block).toNat input.counter.toNat
      input.blockLen.toNat input.flags.toNat = (CV.toO256 (compress32 input)).toNat :=
  Proofs.Crypto.Blake3.Swar.compressNat_eq input

/-- `O256` boundary, for every chaining value, block, counter, length and flags. -/
theorem compressO256_blockWords (cv : O256) (block : BitVec 512) (counter : UInt64)
    (blockLen flags : UInt32) :
    compressO256 cv block counter blockLen flags =
      (compress32 ⟨cv.toCV, blockWords block, counter, blockLen, flags⟩).toO256 :=
  Proofs.Crypto.Blake3.Swar.compressO256_blockWords cv block counter blockLen flags

theorem compressO256_eq (input : Input) :
    compressO256 input.cv.toO256 (blockBits input.block) input.counter input.blockLen input.flags =
      (compress32 input).toO256 :=
  Proofs.Crypto.Blake3.Swar.compressO256_eq input

/-- The drop-in backend. -/
theorem compressSwar_eq : compressSwar = compress32 := Proofs.Crypto.Blake3.Swar.compressSwar_eq

theorem parentNat_eq (root : Bool) (left right : O256) :
    parentNat root left.toNat right.toNat =
      (CV.toO256 (parentOutput compress32 root left.toCV right.toCV)).toNat :=
  Proofs.Crypto.Blake3.Swar.parentNat_eq root left right

theorem parentCVSwar_eq : parentCVSwar = parentCV compress32 := Proofs.Crypto.Blake3.Swar.parentCVSwar_eq

theorem chunkOutputNat_leVal (root : Bool) (chunk : Nat) (bytes : Bytes) :
    chunkOutputNat root chunk bytes.length (leVal bytes) =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, bytes⟩)).toNat :=
  Proofs.Crypto.Blake3.Swar.chunkOutputNat_leVal root chunk bytes

/-- A chunk held as a `KBytes` leaf `leaf n v`. -/
theorem chunkOutputNat_unpack (root : Bool) (chunk n v : Nat) :
    chunkOutputNat root chunk n v =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, unpack n v⟩)).toNat :=
  Proofs.Crypto.Blake3.Swar.chunkOutputNat_unpack root chunk n v

theorem chunkCVSwar_eq : chunkCVSwar = chunkCV compress32 := Proofs.Crypto.Blake3.Swar.chunkCVSwar_eq

theorem rootOutputSwar_eq (tree : BinTree Chunk) :
    rootOutputSwar tree = (rootOutput compress32 tree).toO256 :=
  Proofs.Crypto.Blake3.Swar.rootOutputSwar_eq tree

theorem hashSwar_eq (bytes : Bytes) : hashSwar bytes = hashFold compress32 bytes :=
  Proofs.Crypto.Blake3.Swar.hashSwar_eq bytes

theorem hashFold_compressSwar : hashFold compressSwar = hashFold compress32 := by
  rw [compressSwar_eq]

/-- End to end: the relational specification hashes to `hashSwar`. -/
theorem hash_hashSwar (bytes : Bytes) (valid : validSize bytes.length) :
    hash? (some ∘ compress32) bytes = some (hashSwar bytes) := by
  rw [hashSwar_eq]; exact hash_compress32 bytes valid

end Silmaril.Crypto.Blake3.Swar

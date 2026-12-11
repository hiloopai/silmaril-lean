module

public import Silmaril.Elf.Link.Storeld.SysLoader.ExampleDefs
public import Silmaril.Elf.Link.Storeld.SysLoader.Sha256
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Observations

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example

open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Elf.Link.Storeld (Digest)
open Silmaril.X86.Link (Blob)
open Silmaril.Crypto

/-! The probe digest uses the public SHA-256 definition. For the fixture
checks, read each 64-byte block directly from the blob's packed integer or
from the padding suffix. The equivalence keeps kernel checking away from
repeated walks over the complete file's byte list. -/

private def suffix (n : Nat) : List UInt8 :=
  [padFirstByte] ++ List.replicate (paddingZeroCount n) padZero ++ natToBytesBE64 (n * 8)

private def paddedByte (b : Blob) (k : Nat) : UInt8 :=
  if k < b.len then UInt8.ofBitVec (Blob.byteAt b.n k)
  else (suffix b.len)[k - b.len]?.getD 0

private def numBlocks (b : Blob) : Nat := (b.len + (suffix b.len).length) / 64

private theorem padding_eq (b : Blob) :
    paddingMD (b.bytes.toList.map UInt8.ofBitVec) = b.bytes.toList.map UInt8.ofBitVec ++ suffix b.len := by
  simp only [paddingMD, List.length_map, bytes_length, suffix, List.append_assoc]

private theorem block_eq (b : Blob) (i : Nat) (hi : i < numBlocks b) :
    ((paddingMD (b.bytes.toList.map UInt8.ofBitVec)).drop (64 * i)).take 64 =
      (List.range 64).map (fun k => paddedByte b (64 * i + k)) := by
  rw [padding_eq]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 64
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_map,
      List.getElem?_range hk]
    by_cases h : 64 * i + k < b.len
    · rw [List.getElem?_append_left (by simpa only [List.length_map, bytes_length] using h),
        List.getElem?_map, blob_get b h]
      simp [paddedByte, h]
    · rw [List.getElem?_append_right (by simp only [List.length_map, bytes_length]; omega)]
      simp only [List.length_map, bytes_length, paddedByte, h, ite_false, Option.map_some]
      have bound : 64 * i + k - b.len < (suffix b.len).length := by
        unfold numBlocks at hi
        omega
      rw [List.getElem?_eq_getElem bound]
      rfl
  · rw [List.getElem?_eq_none (by have := List.length_take_le 64 ((b.bytes.toList.map UInt8.ofBitVec ++ suffix b.len).drop (64 * i)); omega),
      List.getElem?_eq_none (by simpa using hk)]

private def hashBlob (b : Blob) : SHA256.State :=
  (List.range (numBlocks b)).foldl (fun st i =>
    SHA256.processBlock st (SHA256.parseBlock ((List.range 64).map (fun k => paddedByte b (64 * i + k))))) SHA256.H0

private theorem hash_eq (b : Blob) :
    SHA256.hash (b.bytes.toList.map UInt8.ofBitVec) = hashBlob b := by
  have n : (paddingMD (b.bytes.toList.map UInt8.ofBitVec)).length / 64 = numBlocks b := by
    rw [padding_eq]; simp only [List.length_append, List.length_map, bytes_length, numBlocks]
  unfold SHA256.hash hashBlob
  dsimp only
  rw [n]
  apply List.foldl_ext _ _ _
  intro st i hi
  rw [block_eq b i (List.mem_range.mp hi)]

private def pack (st : SHA256.State) : Digest :=
  let (h0,h1,h2,h3,h4,h5,h6,h7) := st
  let bs := [h0,h1,h2,h3,h4,h5,h6,h7].flatMap fun w =>
    let (a,b,c,d) := toBytesBE32 w
    [a,b,c,d]
  BitVec.ofNat 256 (Blob.valueLE (bs.map UInt8.toBitVec))

private theorem sha_eq (b : Blob) : sha256 b.bytes.toList = pack (hashBlob b) := by
  unfold sha256 SHA256.digest
  rw [hash_eq]
  generalize hashBlob b = st
  rcases st with ⟨a,b,c,d,e,f,g,h⟩
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem leaf_sha256 : sha256 leafFile.bytes.toList = leafDigest := by
  rw [sha_eq]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem root_sha256 : sha256 rootFile.bytes.toList = rootDigest := by
  rw [sha_eq]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem counter_sha256 : sha256 counterFile.bytes.toList = counterDigest := by
  rw [sha_eq]
  decide +kernel

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example

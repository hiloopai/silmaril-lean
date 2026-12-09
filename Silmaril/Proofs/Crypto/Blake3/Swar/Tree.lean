module

public import Silmaril.Proofs.Crypto.Blake3.Swar.Compress
public import Silmaril.Prelude.Bytes.Digits.Thms
import Mathlib.Tactic

/-! # Parents, chunks and the chunk tree on packed values -/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Swar

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Swar Silmaril.KBytes

theorem ofNat_toO256 (cv : CV) : BitVec.ofNat 256 (CV.toO256 cv).toNat = CV.toO256 cv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (CV.toO256 cv).isLt]

theorem word_ivNat : ∀ i < 8, word ivNat i = iv[i]!.toNat := by decide

/-! ## Parents -/

theorem parentNat_eq (root : Bool) (left right : O256) :
    parentNat root left.toNat right.toNat =
      (CV.toO256 (parentOutput compress32 root left.toCV right.toCV)).toNat := by
  apply compressNat_eq_of_words
  · intro i hi
    rw [word_ivNat i hi, getElem!_pos iv i hi]; rfl
  · intro i hi
    rw [show Nat.add left.toNat (Nat.shiftLeft right.toNat 256) = right.toNat * 2 ^ 256 + left.toNat by
      simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]; ring]
    rw [word_mul_add left.isLt]
    show _ = (left.toCV ++ right.toCV)[i].toNat
    rw [Vector.getElem_append]
    split_ifs <;> simp [O256.toCV, word_toNat]
  · rfl
  · rfl
  · cases root <;> rfl

/-! ## Little-endian bytes -/

theorem leVal_lt (bs : Bytes) : leVal bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [leVal]
  | cons b bs ih =>
    simp only [leVal, List.length_cons, Nat.pow_succ]
    have := b.toNat_lt
    omega

theorem leVal_digit (bs : Bytes) (k : Nat) : leVal bs / 256 ^ k % 256 = (bs[k]?.getD 0).toNat := by
  induction bs generalizing k with
  | nil => simp [leVal]
  | cons b bs ih =>
    have := b.toNat_lt
    cases k with
    | zero => simp [leVal]
    | succ k =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, leVal,
        show (b.toNat + 256 * leVal bs) / 256 = leVal bs by omega, ih]
      simp

theorem mod_two_pow_32_digits (y : Nat) :
    y % 2 ^ 32 = y % 256 + y / 256 % 256 * 256 + y / 256 ^ 2 % 256 * 256 ^ 2 +
      y / 256 ^ 3 % 256 * 256 ^ 3 := by
  omega

theorem pack_bytes (a b c d : UInt8) :
    a.toNat + b.toNat * 256 + c.toNat * 256 ^ 2 + d.toNat * 256 ^ 3 =
      (a.toNat % 256 + b.toNat % 256 * 256 + c.toNat % 256 * 256 ^ 2 + d.toNat % 256 * 256 ^ 3) %
        2 ^ 32 := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  omega

theorem word_leVal (bs : Bytes) {i : Nat} (h : i < 16) :
    word (leVal bs) i = (paddedBlock bs)[i].toNat := by
  have d : ∀ t, leVal bs / 2 ^ (32 * i) / 256 ^ t % 256 = (bs[4 * i + t]?.getD 0).toNat := by
    intro t
    rw [Nat.div_div_eq_div_mul, show 2 ^ (32 * i) * 256 ^ t = 256 ^ (4 * i + t) by
      rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul], leVal_digit]
  simp only [word, mod_eq', Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
  rw [show (4294967296 : Nat) = 2 ^ 32 by norm_num, mod_two_pow_32_digits]
  have d0 := d 0; have d1 := d 1; have d2 := d 2; have d3 := d 3
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one, Nat.add_zero] at d0 d1
  rw [d0, d1, d2, d3]
  simp only [paddedBlock, loadWords, Vector.getElem_ofFn, packWord, Word.pack32LE, ofBytesLE32,
    UInt32.toNat_ofNat']
  exact pack_bytes _ _ _ _

set_option exponentiation.threshold 512 in
theorem pow_256_64 : (256 : Nat) ^ 64 = 2 ^ 512 := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

set_option exponentiation.threshold 512 in
theorem leVal_split (bs : Bytes) :
    leVal bs % 2 ^ 512 = leVal (bs.take 64) ∧ leVal bs >>> 512 = leVal (bs.drop 64) := by
  have e := leVal_append (bs.take 64) (bs.drop 64)
  rw [List.take_append_drop] at e
  have ht := leVal_lt (bs.take 64)
  rw [Nat.shiftRight_eq_div_pow]
  by_cases hl : 64 ≤ bs.length
  · have hlen : (bs.take 64).length = 64 := by simp; omega
    rw [hlen, pow_256_64] at e ht
    rw [e]
    constructor
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, Nat.zero_add]
  · have hd : bs.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, leVal, Nat.mul_zero, Nat.add_zero] at e
    have hlt : leVal bs < 2 ^ 512 := by
      rw [e]; exact Nat.lt_of_lt_of_le ht (by
        rw [← pow_256_64]
        exact Nat.pow_le_pow_right (by norm_num) (by simp))
    rw [hd, leVal, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    exact ⟨e, rfl⟩

/-! ## Chunks -/

theorem compressNat_chunkInput (root first last : Bool) (chunk : Nat) (cv : CV) (bytes : Bytes) :
    compressNat (CV.toO256 cv).toNat (leVal bytes) (if root then 0 else chunk) bytes.length
        ((if first then 1 else 0) + (if last then 2 else 0) + (if root then 8 else 0)) =
      (CV.toO256 (compress32 (chunkInput root first last chunk cv bytes))).toNat := by
  apply compressNat_eq_of_words
  · intro i hi; exact word_toO256 cv hi
  · intro i hi; exact word_leVal bytes hi
  · cases root <;> simp [chunkInput]
  · simp [chunkInput]
  · cases root <;> cases first <;> cases last <;> rfl

theorem chunkChainNat_eq (root : Bool) (chunk : Nat) :
    ∀ (more : Nat) (first : Bool) (cv : CV) (bytes : Bytes),
      chunkChainNat root chunk more first (CV.toO256 cv).toNat bytes.length (leVal bytes) =
        (CV.toO256 (chunkChain compress32 root chunk more first cv bytes)).toNat
  | 0, first, cv, bytes => by
    rw [chunkChainNat, chunkChain, ← compressNat_chunkInput]
    simp [Nat.add_eq]
  | more + 1, first, cv, bytes => by
    rw [chunkChainNat, chunkChain, ← chunkChainNat_eq root chunk more false]
    have h := leVal_split bytes
    simp only [mod_eq', Nat.shiftRight_eq', Nat.sub_eq, h.1, h.2]
    have e := compressNat_chunkInput false first false chunk cv (bytes.take 64)
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero, List.length_take] at e
    rw [Nat.min_comm] at e
    rw [show Nat.min bytes.length 64 = min bytes.length 64 from rfl, e, List.length_drop]

/-- The chunk output on a little-endian value is the chunk output on its bytes. -/
theorem chunkOutputNat_leVal (root : Bool) (chunk : Nat) (bytes : Bytes) :
    chunkOutputNat root chunk bytes.length (leVal bytes) =
      (CV.toO256 (chunkOutput compress32 root ⟨chunk, bytes⟩)).toNat := by
  rw [chunkOutputNat, mod_eq', Nat.mod_eq_of_lt (by simpa [Nat.pow_mul] using leVal_lt bytes),
    show ivNat = (CV.toO256 iv).toNat by decide, chunkChainNat_eq]
  rfl

/-- On a `KBytes` leaf `leaf n v` (bytes `unpack n v`). -/
theorem chunkOutputNat_unpack (root : Bool) (chunk n v : Nat) :
    chunkOutputNat root chunk n v = (CV.toO256 (chunkOutput compress32 root ⟨chunk, unpack n v⟩)).toNat := by
  rw [← chunkOutputNat_leVal, length_unpack, leVal_unpack, chunkOutputNat, chunkOutputNat, mod_eq',
    mod_eq', show 256 ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul], Nat.mod_mod]

/-! ## `O256` interfaces -/

theorem compressO256_eq (input : Input) :
    compressO256 input.cv.toO256 (blockBits input.block) input.counter input.blockLen input.flags =
      (compress32 input).toO256 := by
  rw [compressO256, compressNat_eq, ofNat_toO256]

theorem compressO256_blockWords (cv : O256) (block : BitVec 512) (counter : UInt64)
    (blockLen flags : UInt32) :
    compressO256 cv block counter blockLen flags =
      (compress32 ⟨cv.toCV, blockWords block, counter, blockLen, flags⟩).toO256 := by
  rw [compressO256, compressNat_eq_of_words, ofNat_toO256]
  · intro i hi; simp [O256.toCV, word_toNat]
  · intro i hi
    simp only [blockWords, Vector.getElem_ofFn, UInt32.toNat_ofBitVec, BitVec.extractLsb'_toNat]
    simp [word, mod_eq']
  · exact Nat.mod_eq_of_lt counter.toNat_lt
  · exact Nat.mod_eq_of_lt blockLen.toNat_lt
  · exact Nat.mod_eq_of_lt flags.toNat_lt

theorem cvNat_eq (cv : CV) : cvNat cv = (CV.toO256 cv).toNat := by
  rw [cvNat, pack8_toO256]

theorem blockNat_eq (b : Block) : blockNat b = (blockBits b).toNat := by
  have lo := pack8_toO256 #v[b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]
  have hi := pack8_toO256 #v[b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
    List.getElem_cons_zero] at lo hi
  rw [blockBits, BitVec.toNat_append_eq_mul_add, ← lo, ← hi]
  unfold blockNat
  simp only [Nat.add_eq, Nat.shiftLeft_eq']
  rw [Nat.shiftLeft_eq, Nat.add_comm]

theorem cv_eta (v : CV) : v = #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, h => omega

theorem cvOfNat_toO256 (v : CV) : cvOfNat (CV.toO256 v).toNat = v := by
  conv_rhs => rw [cv_eta v]
  simp (disch := decide) only [cvOfNat, word_toO256, UInt32.ofNat_toNat]

theorem compressSwar_eq : compressSwar = compress32 := by
  funext input
  rw [compressSwar, cvNat_eq, blockNat_eq, compressNat_eq, cvOfNat_toO256]

theorem parentCVSwar_eq : parentCVSwar = parentCV compress32 := by
  funext left right
  rw [parentCVSwar, parentNat_eq, ofNat_toO256]
  rfl

theorem chunkCVSwar_eq : chunkCVSwar = chunkCV compress32 := by
  funext chunk
  rw [chunkCVSwar, chunkOutputNat_leVal, ofNat_toO256]
  rfl

theorem rootOutputSwar_eq (tree : BinTree Chunk) :
    rootOutputSwar tree = (rootOutput compress32 tree).toO256 := by
  cases tree with
  | leaf chunk =>
    simp only [rootOutputSwar, rootOutput, BinTree.foldRoot]
    rw [chunkOutputNat_leVal, ofNat_toO256]
  | node left right =>
    simp only [rootOutputSwar, rootOutput, BinTree.foldRoot, chunkCVSwar_eq, parentCVSwar_eq]
    rw [parentNat_eq, ofNat_toO256]

theorem hashSwar_eq (bytes : Bytes) : hashSwar bytes = hashFold compress32 bytes := by
  rw [hashSwar, hashFold, rootOutputSwar_eq, O256.toCV_toO256]

end Silmaril.Proofs.Crypto.Blake3.Swar

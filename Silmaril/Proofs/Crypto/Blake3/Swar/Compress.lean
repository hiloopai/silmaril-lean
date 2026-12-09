module

public import Silmaril.Proofs.Crypto.Blake3.Swar.Round
public import Silmaril.Crypto.Blake3.O256.Thms
import Mathlib.Tactic

/-! # `compressNat` is `compress32` -/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Swar

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Swar

theorem mod_eq' (x y : Nat) : Nat.mod x y = x % y := rfl

theorem gather_eq (a b c d : Nat) : gather a b c d = rowN a b c d := by
  unfold gather
  simp only [Nat.add_eq, Nat.shiftLeft_eq']
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  unfold rowN
  ring

theorem testBit_word (x i j : Nat) : (word x i).testBit j = (decide (j < 32) && x.testBit (32 * i + j)) := by
  rw [word, mod_eq', Nat.shiftRight_eq', show (4294967296 : Nat) = 2 ^ 32 by norm_num,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem word_toNat (o : O256) (i : Nat) : word o.toNat i = (o.word i).toNat := by
  simp only [word, O256.word, UInt32.toNat_ofBitVec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq',
    mod_eq']

theorem word_toO256 (cv : CV) {i : Nat} (h : i < 8) : word (CV.toO256 cv).toNat i = cv[i].toNat := by
  have e := congrArg (fun v : CV => v[i]) (O256.toCV_toO256 cv)
  simp only [O256.toCV, Vector.getElem_ofFn] at e
  rw [word_toNat, e]

theorem word_shiftRight_128 (x i : Nat) : word (Nat.shiftRight x 128) i = word x (i + 4) := by
  simp only [word, Nat.shiftRight_eq', ← Nat.shiftRight_add]
  congr 2; ring

theorem word_mul_add {x y : Nat} (hy : y < 2 ^ 256) (i : Nat) :
    word (x * 2 ^ 256 + y) i = if i < 8 then word y i else word x (i - 8) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.mul_comm, testBit_word]
  split_ifs with hi
  · rw [testBit_word, Nat.testBit_two_pow_mul_add _ hy]
    by_cases hj : j < 32
    · simp [hj, show 32 * i + j < 256 by omega]
    · simp [hj]
  · rw [testBit_word, Nat.testBit_two_pow_mul_add _ hy]
    by_cases hj : j < 32
    · simp [hj, show ¬ 32 * i + j < 256 by omega, show 32 * i + j - 256 = 32 * (i - 8) + j by omega]
    · simp [hj]

theorem word_append (x y : O256) (i : Nat) :
    word (x ++ y).toNat i = if i < 8 then word y.toNat i else word x.toNat (i - 8) := by
  rw [BitVec.toNat_append_eq_mul_add, word_mul_add y.isLt]

theorem msg_blockBits (b : Block) : Msg.ofNat (blockBits b).toNat = msgU b := by
  simp only [Msg.ofNat, msgU, blockBits, word_append]
  simp (disch := decide) only [word_toO256]
  simp

theorem word_toNat_zero (x : Nat) : word x 0 = x % 2 ^ 32 := by
  simp [word, mod_eq']

theorem word_one (x : Nat) : word x 1 = x >>> 32 % 2 ^ 32 := by
  simp [word, mod_eq']

theorem ivRow_eq : ivRow = rowN iv[0].toNat iv[1].toNat iv[2].toNat iv[3].toNat := by decide

theorem append_eta (cv : CV) (x0 x1 x2 x3 x4 x5 x6 x7 : UInt32) :
    cv ++ #v[x0, x1, x2, x3, x4, x5, x6, x7] =
      #v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], x0, x1, x2, x3, x4, x5, x6, x7] := by
  ext i hi
  rw [Vector.getElem_append]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

theorem initRows_eq (cv : CV) (counter : UInt64) (blockLen flags : UInt32) :
    initRows (CV.toO256 cv).toNat counter.toNat blockLen.toNat flags.toNat =
      rowsU #v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], iv[0], iv[1], iv[2], iv[3],
        counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags] := by
  have hl := blockLen.toNat_lt; have hf := flags.toNat_lt
  simp only [initRows, rowsU, spread, gather_eq, word_shiftRight_128]
  simp (disch := decide) only [word_toO256]
  simp only [rowU, word_toNat_zero, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hf,
    UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd, ivRow_eq, word_one,
    show UInt64.toNat 32 % 64 = 32 from rfl]

/-- `n` specification rounds, each followed by a message permutation. -/
def specRounds : Nat → Block → Block → Block
  | 0, s, _ => s
  | n + 1, s, m => specRounds n (Blake3.round s m) (Blake3.permute m)

theorem rounds_rowsU (s m : Block) : rounds (rowsU s) (msgU m) = rowsU (specRounds 7 s m) := by
  simp only [rounds, round_rowsU, permute_msgU, specRounds]

theorem compressWide_eq (input : Input) :
    compressWide input =
      let F := specRounds 7 (input.cv ++ #v[iv[0], iv[1], iv[2], iv[3], input.counter.toUInt32,
        (input.counter >>> 32).toUInt32, input.blockLen, input.flags]) input.block
      Vector.ofFn fun pos => if low : pos.val < 8 then F[pos.val] ^^^ F[pos.val + 8]
        else F[pos.val] ^^^ input.cv[pos.val - 8] := by
  rfl

theorem lane_rowU (a b c d : UInt32) :
    lane (rowU a b c d) 0 = a.toNat ∧ lane (rowU a b c d) 1 = b.toNat ∧
      lane (rowU a b c d) 2 = c.toNat ∧ lane (rowU a b c d) 3 = d.toNat := by
  have := lt32 a; have := lt32 b; have := lt32 c; have := lt32 d
  simp only [lane, mod_eq', Nat.shiftRight_eq']
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  unfold rowU rowN
  omega

theorem pack8_toO256 (u : CV) :
    pack8 u[0].toNat u[1].toNat u[2].toNat u[3].toNat u[4].toNat u[5].toNat u[6].toNat u[7].toNat =
      (CV.toO256 u).toNat := by
  unfold pack8 CV.toO256
  simp only [BitVec.toNat_append_eq_mul_add]
  simp only [UInt32.toNat_toBitVec, Nat.add_eq, Nat.shiftLeft_eq']
  simp only [Nat.shiftLeft_eq]
  ring

theorem compressNat_eq (input : Input) :
    compressNat (CV.toO256 input.cv).toNat (blockBits input.block).toNat input.counter.toNat
      input.blockLen.toNat input.flags.toNat = (CV.toO256 (compress32 input)).toNat := by
  rw [← pack8_toO256 (compress32 input)]
  unfold compressNat
  rw [initRows_eq, msg_blockBits, ← append_eta, rounds_rowsU]
  simp only [rowsU, xor_rowU, (lane_rowU _ _ _ _).1, (lane_rowU _ _ _ _).2.1,
    (lane_rowU _ _ _ _).2.2.1, (lane_rowU _ _ _ _).2.2.2]
  simp only [compress32, compressWide_eq, Vector.getElem_ofFn]
  rfl

/-- `compressNat` reads only words `0..8` of `cv`, words `0..16` of `block`, words `0..2` of
`counter` and word `0` of `blockLen` and `flags`. -/
theorem compressNat_congr {cv cv' block block' c c' l l' f f' : Nat}
    (hcv : ∀ i < 8, word cv i = word cv' i) (hb : ∀ i < 16, word block i = word block' i)
    (hc0 : word c 0 = word c' 0) (hc1 : word c 1 = word c' 1) (hl : word l 0 = word l' 0)
    (hf : word f 0 = word f' 0) :
    compressNat cv block c l f = compressNat cv' block' c' l' f' := by
  simp only [compressNat, initRows, spread, Msg.ofNat, word_shiftRight_128, Nat.reduceAdd]
  simp (disch := decide) only [hcv, hb, hc0, hc1, hl, hf]

theorem word_mod_two_pow {x n i : Nat} (h : 32 * i + 32 ≤ n) : word (x % 2 ^ n) i = word x i := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_word, testBit_word, Nat.testBit_mod_two_pow]
  by_cases hj : j < 32
  · simp [hj, show 32 * i + j < n by omega]
  · simp [hj]

theorem word_blockBits (b : Block) {i : Nat} (h : i < 16) : word (blockBits b).toNat i = b[i].toNat := by
  have e := congrArg (fun m : Msg => [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7, m.m8, m.m9,
    m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i]?) (msg_blockBits b)
  simp only [Msg.ofNat, msgU] at e
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ => simpa using e
  | _ + 16, h => omega

/-- The backend boundary on raw numbers: any packing whose words are those of `input` gives the
packed `compress32 input`. -/
theorem compressNat_eq_of_words (input : Input) {cv block c l f : Nat}
    (hcv : ∀ (i : Nat) (h : i < 8), word cv i = input.cv[i].toNat)
    (hb : ∀ (i : Nat) (h : i < 16), word block i = input.block[i].toNat)
    (hc : c % 2 ^ 64 = input.counter.toNat) (hl : l % 2 ^ 32 = input.blockLen.toNat)
    (hf : f % 2 ^ 32 = input.flags.toNat) :
    compressNat cv block c l f = (CV.toO256 (compress32 input)).toNat := by
  rw [← compressNat_eq]
  apply compressNat_congr
  · intro i hi; rw [hcv i hi, word_toO256 _ hi]
  · intro i hi; rw [hb i hi, word_blockBits _ hi]
  · rw [← word_mod_two_pow (n := 64) (by omega), hc]
  · rw [← word_mod_two_pow (n := 64) (by omega), hc]
  · rw [word_toNat_zero, word_toNat_zero, hl, Nat.mod_eq_of_lt input.blockLen.toNat_lt]
  · rw [word_toNat_zero, word_toNat_zero, hf, Nat.mod_eq_of_lt input.flags.toNat_lt]

end Silmaril.Proofs.Crypto.Blake3.Swar

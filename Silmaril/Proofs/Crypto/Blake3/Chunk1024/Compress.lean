module

public import Silmaril.Crypto.Blake3.Chunk1024.Defs
public import Silmaril.Proofs.Crypto.Blake3.Wide.Leaves
import Mathlib.Tactic

/-! # `compress1024` is `Swar.chunkOutputNat … 1024`

`round_eq` and `step_eq`: the inlined round is definitionally `Wide.round (width 1)`, so one
`step` is one `compress32` (`Wide.stepW_eq` at width 1). `chain_eq` follows the sixteen blocks of
the specification chain `chainCV`; `rootChain_toNat` and `Wide.chainCV_toNat` connect the last
block, with and without ROOT, to #6961's `Swar.chunkOutputNat`.
-/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Chunk1024

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Wide
open Silmaril.Proofs.Crypto.Blake3.Wide
open Silmaril.Crypto.Blake3.Swar (Rows Msg)

theorem width1 : width 1 = ⟨0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff,
    0x10000000000000000000000000000000000000000000000000000000000000001,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 64, 128, 192, 1,
    Chunk1024.ivA, Chunk1024.ivB⟩ := by
  simp only [width, Width.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem round_eq (a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) :
    Chunk1024.round a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 =
      Wide.round (width 1) ⟨a, b, c, d⟩ ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := by
  rw [width1]; rfl

theorem step_eq (a b d blk : Nat) :
    Chunk1024.step a b d blk = stepW (width 1) a b d (Swar.Msg.ofNat blk) := by
  rw [width1]; rfl

/-! ## One block -/

theorem word_shift (v t i : Nat) :
    Swar.word (Nat.shiftRight v (512 * t)) i = Swar.word v (16 * t + i) := by
  simp only [Swar.word, Nat.shiftRight_eq', ← Nat.shiftRight_add]; congr 2; ring

theorem msg_of_words {blk V t : Nat} (h : ∀ i < 16, Swar.word blk i = Swar.word V (16 * t + i)) :
    Swar.Msg.ofNat blk = msgW 1 (fun _ => blockOf V t) := by
  have h' : ∀ i < 16, Swar.word blk i = slots 1 (fun _ => (blockOf V t)[i]!) := by
    intro i hi
    simp only [slots, planeP_succ, planeP_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    rw [h i hi, getElem!_pos _ i hi, blockOf_toNat V t hi]
  simp only [Swar.Msg.ofNat, msgW]
  rw [h' 0 (by decide), h' 1 (by decide), h' 2 (by decide), h' 3 (by decide), h' 4 (by decide),
    h' 5 (by decide), h' 6 (by decide), h' 7 (by decide), h' 8 (by decide), h' 9 (by decide),
    h' 10 (by decide), h' 11 (by decide), h' 12 (by decide), h' 13 (by decide), h' 14 (by decide),
    h' 15 (by decide)]
  rfl

theorem msg_eq (v t : Nat) :
    Swar.Msg.ofNat (Nat.shiftRight v (512 * t)) = msgW 1 (fun _ => blockOf v t) := by
  have h : ∀ i < 16, Swar.word (Nat.shiftRight v (512 * t)) i = slots 1 (fun _ => (blockOf v t)[i]!) := by
    intro i hi
    simp only [slots, planeP_succ, planeP_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    rw [word_shift, getElem!_pos _ i hi, blockOf_toNat v t hi]
  simp only [Swar.Msg.ofNat, msgW]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide),
    h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide),
    h 15 (by decide)]
  rfl

/-- The `d` row of a chunk block with counter `chunk` and flags `f`. -/
theorem dRow_eq (chunk f : Nat) (hf : f < 2 ^ 32) (C : CV) (B : Block) :
    Nat.add (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (Nat.shiftLeft f 192) =
      wrow 1 (fun l _ => dLane ⟨C, B, UInt64.ofNat chunk, 64, UInt32.ofNat f⟩ l) := by
  rw [wrow_one, Swar.gather_eq]
  simp only [dLane, Swar.rowU, Swar.rowN, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    Nat.reduceMod, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat,
    UInt32.toNat_ofNat_of_lt' hf, Swar.word_toNat_zero, Swar.word_one, Nat.shiftRight_eq_div_pow]
  have h1 : (UInt64.ofNat chunk).toNat = chunk % 2 ^ 64 := by simp
  rw [h1, show (32 % 2 ^ 64 % 64 : Nat) = 32 from rfl, show (64 : UInt32).toNat = 64 from rfl]
  omega

theorem dRow0_eq (chunk : Nat) (C : CV) (B : Block) :
    Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0 =
      wrow 1 (fun l _ => dLane ⟨C, B, UInt64.ofNat chunk, 64, 0⟩ l) := by
  have := dRow_eq chunk 0 (by decide) C B
  simpa [Nat.add_eq, Nat.shiftLeft_eq] using this

theorem dRoot_eq (C : CV) (B : Block) :
    Swar.gather 0 0 64 10 = wrow 1 (fun l _ => dLane ⟨C, B, UInt64.ofNat 0, 64, 10⟩ l) := by
  have := dRow_eq 0 10 (by decide) C B
  rw [show UInt32.ofNat 10 = 10 from rfl] at this
  rw [← this]
  decide

/-- One block on rows. -/
theorem step_spec (C : CV) (inp : Input) (hcv : inp.cv = C) (d blk : Nat)
    (hd : d = wrow 1 (fun l _ => dLane inp l)) (hm : Swar.Msg.ofNat blk = msgW 1 (fun _ => inp.block)) :
    Chunk1024.step (cvRowsW 1 (fun _ => C)).a (cvRowsW 1 (fun _ => C)).b d blk =
      cvRowsW 1 (fun _ => compress32 inp) := by
  subst hcv
  rw [step_eq, hd, hm]
  have := stepW_eq 1 (fun _ => inp)
  simp only [cvRowsW]
  exact this

theorem ivA_rows : Chunk1024.ivA = (cvRowsW 1 (fun _ => iv)).a := by
  have h := ivA_eq 1
  rw [width1] at h
  simp only [cvRowsW]
  exact h

theorem ivB_rows : Chunk1024.ivB = (cvRowsW 1 (fun _ => iv)).b := by
  have h := ivB_eq 1
  rw [width1] at h
  simp only [cvRowsW]
  exact h

/-! ## The sixteen blocks -/

/-- One block of the chain: rows of `chainCV V chunk t` to rows of `chainCV V chunk (t + 1)`, for
any `d` row with flags `flagsOf t` and any block value whose words are block `t` of `V`. -/
theorem block_step (V chunk t t' : Nat) (ht : t + 1 = t') (d blk : Nat)
    (hd : d = wrow 1 (fun l _ => dLane ⟨chainCV V chunk t, blockOf V t, UInt64.ofNat chunk, 64, flagsOf t⟩ l))
    (hb : ∀ i < 16, Swar.word blk i = Swar.word V (16 * t + i)) :
    Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk t)).a (cvRowsW 1 (fun _ => chainCV V chunk t)).b
      d blk = cvRowsW 1 (fun _ => chainCV V chunk t') :=
  ht ▸ step_spec _ ⟨chainCV V chunk t, blockOf V t, UInt64.ofNat chunk, 64, flagsOf t⟩ rfl _ _ hd
    (msg_of_words hb)

theorem dMid (chunk : Nat) (C : CV) (B : Block) {t : Nat} (h0 : t ≠ 0) (h15 : t ≠ 15) :
    Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0 =
      wrow 1 (fun l _ => dLane ⟨C, B, UInt64.ofNat chunk, 64, flagsOf t⟩ l) := by
  rw [dRow0_eq chunk C B]
  unfold flagsOf; simp [h0, h15]

/-! ## The root output -/

/-- The remaining blocks `t …` of a chunk, the last one with ROOT and counter `0`. -/
def chainFromRoot (v ctr : Nat) : Nat → Nat → CV → CV
  | t, 0, cv => compress32 ⟨cv, blockOf v t, UInt64.ofNat 0, 64, 10⟩
  | t, m + 1, cv => chainFromRoot v ctr (t + 1) m (compress32 ⟨cv, blockOf v t, UInt64.ofNat ctr, 64, flagsOf t⟩)

theorem chainFromRoot_chainCV (v ctr : Nat) : ∀ m t,
    chainFromRoot v ctr t m (chainCV v ctr t) =
      compress32 ⟨chainCV v ctr (t + m), blockOf v (t + m), UInt64.ofNat 0, 64, 10⟩ := by
  intro m
  induction m with
  | zero => intro t; rfl
  | succ m ih =>
    intro t
    show chainFromRoot v ctr (t + 1) m (chainCV v ctr (t + 1)) = _
    rw [ih (t + 1), show t + 1 + m = t + (m + 1) by ring]

theorem chunkChainNat_root (v ctr : Nat) : ∀ m t (cv : CV), m + t = 15 →
    Swar.chunkChainNat true ctr m (decide (t = 0)) (CV.toO256 cv).toNat (64 * (m + 1))
        ((v % 2 ^ 8192) >>> (512 * t)) =
      (CV.toO256 (chainFromRoot v ctr t m cv)).toNat := by
  intro m
  induction m with
  | zero =>
    intro t cv h
    obtain rfl : t = 15 := by omega
    show Swar.compressNat (CV.toO256 cv).toNat ((v % 2 ^ 8192) >>> (512 * 15)) 0 64 10 = _
    rw [compress_block cv v 0 15 _ 10 (by decide) (fun i hi => word_block v 15 i (by omega))]
    rfl
  | succ m ih =>
    intro t cv h
    simp only [Swar.chunkChainNat, chainFromRoot]
    have hb : ∀ i < 16, Swar.word (Nat.mod ((v % 2 ^ 8192) >>> (512 * t)) (2 ^ 512)) i =
        Swar.word v (16 * t + i) := by
      intro i hi
      rw [Swar.mod_eq', Swar.word_mod_two_pow (by omega), word_block v t i (by omega)]
    have hf : (if decide (t = 0) = true then 1 else 0) < 2 ^ 32 := by
      by_cases h0 : t = 0 <;> simp [h0]
    have hmin : Nat.min (64 * (m + 1 + 1)) 64 = 64 := by simp
    rw [hmin, compress_block cv v ctr t _ _ hf hb]
    have hft : UInt32.ofNat (if decide (t = 0) = true then 1 else 0) = flagsOf t := by
      unfold flagsOf; by_cases h0 : t = 0 <;> simp [h0, show t ≠ 15 by omega]
    rw [hft]
    have e1 : Nat.sub (64 * (m + 1 + 1)) 64 = 64 * (m + 1) := by
      show 64 * (m + 1 + 1) - 64 = _; omega
    have e2 : Nat.shiftRight ((v % 2 ^ 8192) >>> (512 * t)) 512 = (v % 2 ^ 8192) >>> (512 * (t + 1)) := by
      rw [Nat.shiftRight_eq', ← Nat.shiftRight_add, show 512 * t + 512 = 512 * (t + 1) by ring]
    have ih' := ih (t + 1) (compress32 ⟨cv, blockOf v t, UInt64.ofNat ctr, 64, flagsOf t⟩) (by omega)
    simp only [show decide (t + 1 = 0) = false by simp] at ih'
    rw [e1, e2, ih']

set_option exponentiation.threshold 8192 in
theorem rootChain_toNat (v ctr : Nat) :
    (CV.toO256 (compress32 ⟨chainCV v ctr 15, blockOf v 15, UInt64.ofNat 0, 64, 10⟩)).toNat =
      Swar.chunkOutputNat true ctr 1024 v := by
  rw [show chainCV v ctr 15 = chainCV v ctr (0 + 15) from rfl, ← chainFromRoot_chainCV v ctr 15 0,
    show chainCV v ctr 0 = iv from rfl]
  have := chunkChainNat_root v ctr 15 0 iv (by decide)
  simp only [Nat.mul_zero, Nat.shiftRight_zero] at this
  rw [← this]
  rfl

/-! ## `chunk16` -/

/-- **The core theorem.** If block `t` has the words of block `t` of `V` (words `16 t … 16 t + 15`),
`chunk16` is #6961's `chunkOutputNat` on `V`: the chaining value (`root = false`) or the root
output (`root = true`). -/
theorem chunk16_eq (root : Bool) (chunk V : Nat) (bl : Nat → Nat)
    (h : ∀ t < 16, ∀ i < 16, Swar.word (bl t) i = Swar.word V (16 * t + i)) :
    Chunk1024.chunk16 root chunk (bl 0) (bl 1) (bl 2) (bl 3) (bl 4) (bl 5) (bl 6) (bl 7) (bl 8) (bl 9) (bl 10) (bl 11) (bl 12) (bl 13) (bl 14) (bl 15) = Swar.chunkOutputNat root chunk 1024 V := by
  have e0 : Chunk1024.step Chunk1024.ivA Chunk1024.ivB (Nat.add (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (Nat.shiftLeft 1 192)) (bl 0) =
      (cvRowsW 1 (fun _ => chainCV V chunk 1)) := by
    rw [ivA_rows, ivB_rows]
    exact block_step V chunk 0 1 rfl _ _ (by rw [dRow_eq chunk 1 (by decide)]; rfl) (h 0 (by decide))
  have e1 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 1)).a (cvRowsW 1 (fun _ => chainCV V chunk 1)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 1) = (cvRowsW 1 (fun _ => chainCV V chunk 2)) :=
    block_step V chunk 1 2 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 1 (by decide))
  have e2 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 2)).a (cvRowsW 1 (fun _ => chainCV V chunk 2)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 2) = (cvRowsW 1 (fun _ => chainCV V chunk 3)) :=
    block_step V chunk 2 3 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 2 (by decide))
  have e3 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 3)).a (cvRowsW 1 (fun _ => chainCV V chunk 3)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 3) = (cvRowsW 1 (fun _ => chainCV V chunk 4)) :=
    block_step V chunk 3 4 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 3 (by decide))
  have e4 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 4)).a (cvRowsW 1 (fun _ => chainCV V chunk 4)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 4) = (cvRowsW 1 (fun _ => chainCV V chunk 5)) :=
    block_step V chunk 4 5 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 4 (by decide))
  have e5 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 5)).a (cvRowsW 1 (fun _ => chainCV V chunk 5)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 5) = (cvRowsW 1 (fun _ => chainCV V chunk 6)) :=
    block_step V chunk 5 6 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 5 (by decide))
  have e6 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 6)).a (cvRowsW 1 (fun _ => chainCV V chunk 6)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 6) = (cvRowsW 1 (fun _ => chainCV V chunk 7)) :=
    block_step V chunk 6 7 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 6 (by decide))
  have e7 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 7)).a (cvRowsW 1 (fun _ => chainCV V chunk 7)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 7) = (cvRowsW 1 (fun _ => chainCV V chunk 8)) :=
    block_step V chunk 7 8 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 7 (by decide))
  have e8 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 8)).a (cvRowsW 1 (fun _ => chainCV V chunk 8)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 8) = (cvRowsW 1 (fun _ => chainCV V chunk 9)) :=
    block_step V chunk 8 9 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 8 (by decide))
  have e9 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 9)).a (cvRowsW 1 (fun _ => chainCV V chunk 9)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 9) = (cvRowsW 1 (fun _ => chainCV V chunk 10)) :=
    block_step V chunk 9 10 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 9 (by decide))
  have e10 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 10)).a (cvRowsW 1 (fun _ => chainCV V chunk 10)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 10) = (cvRowsW 1 (fun _ => chainCV V chunk 11)) :=
    block_step V chunk 10 11 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 10 (by decide))
  have e11 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 11)).a (cvRowsW 1 (fun _ => chainCV V chunk 11)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 11) = (cvRowsW 1 (fun _ => chainCV V chunk 12)) :=
    block_step V chunk 11 12 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 11 (by decide))
  have e12 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 12)).a (cvRowsW 1 (fun _ => chainCV V chunk 12)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 12) = (cvRowsW 1 (fun _ => chainCV V chunk 13)) :=
    block_step V chunk 12 13 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 12 (by decide))
  have e13 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 13)).a (cvRowsW 1 (fun _ => chainCV V chunk 13)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 13) = (cvRowsW 1 (fun _ => chainCV V chunk 14)) :=
    block_step V chunk 13 14 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 13 (by decide))
  have e14 : Chunk1024.step (cvRowsW 1 (fun _ => chainCV V chunk 14)).a (cvRowsW 1 (fun _ => chainCV V chunk 14)).b (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (bl 14) = (cvRowsW 1 (fun _ => chainCV V chunk 15)) :=
    block_step V chunk 14 15 rfl _ _ (dMid chunk _ _ (by decide) (by decide)) (h 14 (by decide))
  simp only [Chunk1024.chunk16, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  cases root with
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    rw [block_step V chunk 15 16 rfl _ _ (by rw [dRow_eq chunk 2 (by decide)]; rfl) (h 15 (by decide)),
      pack_cvRowsW]
    exact chainCV_toNat V chunk
  | true =>
    simp only [ite_true]
    rw [step_spec (chainCV V chunk 15) ⟨chainCV V chunk 15, blockOf V 15, UInt64.ofNat 0, 64, 10⟩ rfl
      _ _ (dRoot_eq _ _) (msg_of_words (h 15 (by decide))), pack_cvRowsW]
    exact rootChain_toNat V chunk

theorem compress1024_eq (root : Bool) (chunk v : Nat) :
    Chunk1024.compress1024 root chunk v = Swar.chunkOutputNat root chunk 1024 v :=
  chunk16_eq root chunk v (fun t => Nat.shiftRight v (512 * t)) (fun t _ i _ => word_shift v t i)

end Silmaril.Proofs.Crypto.Blake3.Chunk1024

namespace Silmaril.Proofs.Crypto.Blake3.Chunk1024

open Silmaril.Crypto Silmaril.Crypto.Blake3

theorem chunkTree_1024 (bytes : Bytes) (h : bytes.length = 1024) :
    chunkTree 1024 0 bytes = .leaf ⟨0, bytes⟩ := by
  unfold chunkTree
  rw [h, show chunkCount 1024 1024 = 1 from rfl, BinTree.balanced]
  simp [chunkAt, List.take_of_length_le, h]

theorem hashSwar_eq (bytes : Bytes) (h : bytes.length = 1024) :
    Swar.hashSwar bytes =
      digestBytes (O256.toCV (BitVec.ofNat 256 (Chunk1024.compress1024 true 0 (KBytes.leVal bytes)))) := by
  unfold Swar.hashSwar
  rw [chunkTree_1024 bytes h, compress1024_eq]
  show digestBytes (O256.toCV (BitVec.ofNat 256 (Swar.chunkOutputNat true 0 bytes.length (KBytes.leVal bytes)))) = _
  rw [h]

end Silmaril.Proofs.Crypto.Blake3.Chunk1024

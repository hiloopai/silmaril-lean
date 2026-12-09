module

public import Silmaril.Proofs.Crypto.Blake3.Wide.Tree
import Mathlib.Tactic

/-! # The leaf stage: `2^q` full chunks at once

`leafRows_eq`: after the sixteen wide block compressions, slot `s` holds the chaining value of
chunk `brev q s` (`chainCV`, the specification chain of one full chunk). `chainCV_toNat` connects
`chainCV` to #6961's `Swar.chunkOutputNat`, and `tree_eq` / `tree_root_eq` give the whole tree.
-/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Wide

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Wide
open Silmaril.Crypto.Blake3.Swar (Rows Msg)

/-! ## Interleaved chunks -/

theorem scatter_spread_n (n q : Nat) (vals : List Nat) (hlen : vals.length = 2 ^ q) :
    scatter q (spread n (64 * 2 ^ q)) vals =
      planeP (64 * 2 ^ q) (2 ^ n) (fun w => slots (2 ^ q) (fun s => UInt32.ofNat (Swar.word vals[brev q s]! w))) := by
  have hS : 64 ≤ 64 * 2 ^ q := by have := Nat.one_le_two_pow (n := q); omega
  rw [scatter_eq, hlen]
  simp only [spread_eq n hS, planeP_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [slots, toNat_ofNat_word]
  rw [← sum_brev q (fun t => Swar.word vals[t]! w), Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Value `m` of a plane. -/
theorem planeP_extract {w n m : Nat} {P : Nat → Nat} (hm : m < n) (hP : ∀ i < n, P i < 2 ^ w) :
    planeP w n P / 2 ^ (w * m) % 2 ^ w = P m := by
  have e1 : planeP w n P = planeP w m P + 2 ^ (w * m) * planeP w (n - m) (fun i => P (m + i)) := by
    rw [← planeP_append, Nat.add_sub_cancel' (by omega)]
  have hlt : planeP w m P < 2 ^ (w * m) := planeP_lt fun i hi => hP i (by omega)
  rw [e1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have e2 : planeP w (n - m) (fun i => P (m + i)) =
      planeP w 1 (fun i => P (m + i)) + 2 ^ (w * 1) * planeP w (n - m - 1) (fun i => P (m + (1 + i))) := by
    rw [← planeP_append, Nat.add_sub_cancel' (by omega)]
  rw [e2, Nat.mul_one, Nat.add_mul_mod_self_left]
  simp only [planeP_succ, planeP_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero]
  exact Nat.mod_eq_of_lt (hP m hm)

/-- Block `t` of a chunk value as specification words. -/
def blockOf (v t : Nat) : Block := Vector.ofFn fun i : Fin 16 => UInt32.ofNat (Swar.word v (16 * t + i))

theorem msgPlanes_eq (q : Nat) (vals : List Nat) (hlen : vals.length = 2 ^ q) {t : Nat} (ht : t < 16) :
    msgPlanes (64 * 2 ^ q) (scatter q (spread 8 (64 * 2 ^ q)) vals) t =
      msgW (2 ^ q) (fun s => blockOf vals[brev q s]! t) := by
  rw [scatter_spread_n 8 q vals hlen]
  set P := fun w => slots (2 ^ q) (fun s => UInt32.ofNat (Swar.word vals[brev q s]! w))
  have hP : ∀ i < 2 ^ 8, P i < 2 ^ (64 * 2 ^ q) := fun i _ => slots_lt _ _
  have hw : ∀ i < 16, Nat.land (Nat.shiftRight (Nat.shiftRight (planeP (64 * 2 ^ q) (2 ^ 8) P)
      (Nat.mul (Nat.mul 16 (64 * 2 ^ q)) t)) (Nat.mul (64 * 2 ^ q) i)) (Nat.sub (2 ^ (64 * 2 ^ q)) 1) =
      slots (2 ^ q) (fun s => (blockOf vals[brev q s]! t)[i]!) := by
    intro i hi
    simp only [Nat.mul_eq, Nat.sub_eq, land_two_pow_sub_one, shiftRight_eq_div, Nat.div_div_eq_div_mul,
      ← Nat.pow_add]
    rw [show 16 * (64 * 2 ^ q) * t + 64 * 2 ^ q * i = 64 * 2 ^ q * (16 * t + i) by ring,
      planeP_extract (by omega) hP]
    exact slots_congr fun s _ => by simp [blockOf, getElem!_pos, hi]
  simp only [msgPlanes]
  rw [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide), hw 4 (by decide),
    hw 5 (by decide), hw 6 (by decide), hw 7 (by decide), hw 8 (by decide), hw 9 (by decide),
    hw 10 (by decide), hw 11 (by decide), hw 12 (by decide), hw 13 (by decide), hw 14 (by decide),
    hw 15 (by decide)]
  rfl

/-! ## Counters -/

theorem scatterIdx_aux (q : Nat) (f : Nat → Nat) : ∀ N acc,
    (Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
      (fun j ih acc => ih (Nat.add acc (Nat.shiftLeft (f j) (Nat.mul 64 (brev q j))))) N acc) =
      acc + ∑ j ∈ Finset.range N, f j * 2 ^ (64 * brev q j) := by
  intro N
  induction N with
  | zero => intro acc; simp
  | succ N ih =>
    intro acc
    show (Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
      (fun j ih acc => ih (Nat.add acc (Nat.shiftLeft (f j) (Nat.mul 64 (brev q j))))) N
      (Nat.add acc (Nat.shiftLeft (f N) (Nat.mul 64 (brev q N))))) = _
    rw [ih, Finset.sum_range_succ]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_eq]
    ring

theorem scatterIdx_eq (q : Nat) (f : Nat → Nat) :
    scatterIdx q f = planeP 64 (2 ^ q) (fun s => f (brev q s)) := by
  unfold scatterIdx; rw [scatterIdx_aux, Nat.zero_add, sum_brev]

/-- The `d` row of `2^q` chunks with counters `first + brev q s` and flags `f`. -/
theorem dRow_eq (q first f : Nat) (hf : f < 2 ^ 32) :
    Nat.add (gather (width (2 ^ q)).u
        (scatterIdx q fun j => Nat.land (Nat.add first j) 0xFFFFFFFF)
        (scatterIdx q fun j => Nat.land (Nat.shiftRight (Nat.add first j) 32) 0xFFFFFFFF)
        (Nat.mul 64 (width (2 ^ q)).ones) 0)
      (Nat.shiftLeft (Nat.mul f (width (2 ^ q)).ones) (width (2 ^ q)).u3) =
    wrow (2 ^ q) (fun l s => dLane ⟨iv, iv ++ iv, UInt64.ofNat (first + brev q s), 64, UInt32.ofNat f⟩ l) := by
  have hu : (width (2 ^ q)).u = 64 * 2 ^ q := rfl
  have hu3 : (width (2 ^ q)).u3 = Nat.mul 3 (Nat.mul 64 (2 ^ q)) := rfl
  have ho : (width (2 ^ q)).ones = rep 1 64 (2 ^ q) := rfl
  rw [hu, hu3, ho, ones_eq, ones_eq]
  simp only [scatterIdx_eq]
  have e0 : planeP 64 (2 ^ q) (fun s => Nat.land (Nat.add first (brev q s)) 0xFFFFFFFF) =
      slots (2 ^ q) (fun s => dLane ⟨iv, iv ++ iv, UInt64.ofNat (first + brev q s), 64, UInt32.ofNat f⟩ 0) :=
    planeP_congr fun s _ => by
      simp only [dLane, Nat.add_eq]
      show (first + brev q s) &&& 0xFFFFFFFF = _
      rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp
  have e1 : planeP 64 (2 ^ q) (fun s => Nat.land (Nat.shiftRight (Nat.add first (brev q s)) 32) 0xFFFFFFFF) =
      slots (2 ^ q) (fun s => dLane ⟨iv, iv ++ iv, UInt64.ofNat (first + brev q s), 64, UInt32.ofNat f⟩ 1) :=
    planeP_congr fun s _ => by
      simp only [dLane, Nat.add_eq]
      show ((first + brev q s) >>> 32) &&& 0xFFFFFFFF = _
      rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
        List.getElem_cons_zero, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
      show _ = (first + brev q s) % 2 ^ 64 / 2 ^ (32 % 64) % 2 ^ 32
      rw [show (2 : Nat) ^ (32 % 64) = 4294967296 from rfl]
      omega
  have e2 : planeP 64 (2 ^ q) (fun _ => 64) =
      slots (2 ^ q) (fun s => dLane ⟨iv, iv ++ iv, UInt64.ofNat (first + brev q s), 64, UInt32.ofNat f⟩ 2) :=
    planeP_congr fun s _ => rfl
  have e3 : planeP 64 (2 ^ q) (fun _ => f) =
      slots (2 ^ q) (fun s => dLane ⟨iv, iv ++ iv, UInt64.ofNat (first + brev q s), 64, UInt32.ofNat f⟩ 3) :=
    planeP_congr fun s _ => by
      show f = (UInt32.ofNat f).toNat
      rw [UInt32.toNat_ofNat_of_lt' hf]
  rw [wrow, ← e0, ← e1, ← e2, ← e3]
  simp only [gather_eq, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_eq]
  ring

/-! ## The chain of one chunk -/

/-- The flags of block `t` of a full chunk. -/
def flagsOf (t : Nat) : UInt32 := if t = 0 then 1 else if t = 15 then 2 else 0

/-- The chaining value after `t` blocks of the full chunk `v` with counter `ctr`. -/
def chainCV (v ctr : Nat) : Nat → CV
  | 0 => iv
  | t + 1 => compress32 ⟨chainCV v ctr t, blockOf v t, UInt64.ofNat ctr, 64, flagsOf t⟩

/-- One wide block step. -/
theorem step_chain (q first : Nat) (vals : List Nat) (hlen : vals.length = 2 ^ q) {t : Nat}
    (ht : t < 16) (f : Nat) (hf : f < 2 ^ 32) (hft : UInt32.ofNat f = flagsOf t) :
    stepW (width (2 ^ q)) (cvRowsW (2 ^ q) (fun s => chainCV vals[brev q s]! (first + brev q s) t)).a
        (cvRowsW (2 ^ q) (fun s => chainCV vals[brev q s]! (first + brev q s) t)).b
        (Nat.add (gather (width (2 ^ q)).u
          (scatterIdx q fun j => Nat.land (Nat.add first j) 0xFFFFFFFF)
          (scatterIdx q fun j => Nat.land (Nat.shiftRight (Nat.add first j) 32) 0xFFFFFFFF)
          (Nat.mul 64 (width (2 ^ q)).ones) 0)
          (Nat.shiftLeft (Nat.mul f (width (2 ^ q)).ones) (width (2 ^ q)).u3))
        (msgPlanes (width (2 ^ q)).u (scatter q (spread 8 (width (2 ^ q)).u) vals) t) =
      cvRowsW (2 ^ q) (fun s => chainCV vals[brev q s]! (first + brev q s) (t + 1)) := by
  let inp : Nat → Input := fun s =>
    ⟨chainCV vals[brev q s]! (first + brev q s) t, blockOf vals[brev q s]! t,
      UInt64.ofNat (first + brev q s), 64, flagsOf t⟩
  have hd : Nat.add (gather (width (2 ^ q)).u
          (scatterIdx q fun j => Nat.land (Nat.add first j) 0xFFFFFFFF)
          (scatterIdx q fun j => Nat.land (Nat.shiftRight (Nat.add first j) 32) 0xFFFFFFFF)
          (Nat.mul 64 (width (2 ^ q)).ones) 0)
          (Nat.shiftLeft (Nat.mul f (width (2 ^ q)).ones) (width (2 ^ q)).u3) =
      wrow (2 ^ q) (fun l j => dLane (inp j) l) := by
    rw [dRow_eq q first f hf, hft]; rfl
  have hm : msgPlanes (width (2 ^ q)).u (scatter q (spread 8 (width (2 ^ q)).u) vals) t =
      msgW (2 ^ q) (fun j => (inp j).block) := msgPlanes_eq q vals hlen ht
  rw [hd, hm]
  exact stepW_eq (2 ^ q) inp

theorem flags0 {t : Nat} : UInt32.ofNat 0 = flagsOf t ↔ t ≠ 0 ∧ t ≠ 15 := by
  unfold flagsOf; split_ifs <;> simp_all

theorem leafRows_eq (q first : Nat) (vals : List Nat) (hlen : vals.length = 2 ^ q) :
    leafRows q first vals = cvRowsW (2 ^ q) (fun s => chainCV vals[brev q s]! (first + brev q s) 16) := by
  have h0 : stepW (width (2 ^ q)) (width (2 ^ q)).ivA (width (2 ^ q)).ivB
      (Nat.add (gather (width (2 ^ q)).u
          (scatterIdx q fun j => Nat.land (Nat.add first j) 0xFFFFFFFF)
          (scatterIdx q fun j => Nat.land (Nat.shiftRight (Nat.add first j) 32) 0xFFFFFFFF)
          (Nat.mul 64 (width (2 ^ q)).ones) 0) (Nat.shiftLeft (width (2 ^ q)).ones (width (2 ^ q)).u3))
      (msgPlanes (width (2 ^ q)).u (scatter q (spread 8 (width (2 ^ q)).u) vals) 0) =
      cvRowsW (2 ^ q) (fun s => chainCV vals[brev q s]! (first + brev q s) 1) := by
    have := step_chain q first vals hlen (t := 0) (by decide) 1 (by decide) rfl
    rw [← this]
    congr 1
    · rw [ivA_eq]; rfl
    · rw [ivB_eq]; rfl
    · congr 2; rw [Nat.mul_eq, Nat.one_mul]
  have hmid : ∀ n t, 1 ≤ t → t + n ≤ 15 →
      (Nat.rec (motive := fun _ => Nat → Rows → Rows) (fun _ r => r)
        (fun _ ih t r => ih (Nat.succ t) (stepW (width (2 ^ q)) r.a r.b
          (gather (width (2 ^ q)).u
            (scatterIdx q fun j => Nat.land (Nat.add first j) 0xFFFFFFFF)
            (scatterIdx q fun j => Nat.land (Nat.shiftRight (Nat.add first j) 32) 0xFFFFFFFF)
            (Nat.mul 64 (width (2 ^ q)).ones) 0)
          (msgPlanes (width (2 ^ q)).u (scatter q (spread 8 (width (2 ^ q)).u) vals) t))) n t
        (cvRowsW (2 ^ q) (fun s => chainCV vals[brev q s]! (first + brev q s) t))) =
      cvRowsW (2 ^ q) (fun s => chainCV vals[brev q s]! (first + brev q s) (t + n)) := by
    intro n
    induction n with
    | zero => intro t _ _; rfl
    | succ n ih =>
      intro t h1 h2
      show (Nat.rec (motive := fun _ => Nat → Rows → Rows) (fun _ r => r) _ n (Nat.succ t) _) = _
      have := step_chain q first vals hlen (t := t) (by omega) 0 (by decide) (flags0.mpr ⟨by omega, by omega⟩)
      have e : Nat.add (gather (width (2 ^ q)).u
            (scatterIdx q fun j => Nat.land (Nat.add first j) 0xFFFFFFFF)
            (scatterIdx q fun j => Nat.land (Nat.shiftRight (Nat.add first j) 32) 0xFFFFFFFF)
            (Nat.mul 64 (width (2 ^ q)).ones) 0)
            (Nat.shiftLeft (Nat.mul 0 (width (2 ^ q)).ones) (width (2 ^ q)).u3) =
          gather (width (2 ^ q)).u
            (scatterIdx q fun j => Nat.land (Nat.add first j) 0xFFFFFFFF)
            (scatterIdx q fun j => Nat.land (Nat.shiftRight (Nat.add first j) 32) 0xFFFFFFFF)
            (Nat.mul 64 (width (2 ^ q)).ones) 0 := by
        simp [Nat.mul_eq, Nat.add_eq, Nat.shiftLeft_eq]
      rw [e] at this
      rw [this, ih (t + 1) (by omega) (by omega), show t + 1 + n = t + (n + 1) by ring]
  unfold leafRows
  simp only []
  rw [h0, hmid 14 1 (by decide) (by decide)]
  exact step_chain q first vals hlen (t := 15) (by decide) 2 (by decide) rfl

/-! ## Connection to `Swar.chunkOutputNat` -/

/-- The remaining blocks `t …` of a chunk, from chaining value `cv` (`m + 1` blocks). -/
def chainFrom (v ctr : Nat) : Nat → Nat → CV → CV
  | t, 0, cv => compress32 ⟨cv, blockOf v t, UInt64.ofNat ctr, 64, flagsOf t⟩
  | t, m + 1, cv => chainFrom v ctr (t + 1) m (compress32 ⟨cv, blockOf v t, UInt64.ofNat ctr, 64, flagsOf t⟩)

theorem chainFrom_chainCV (v ctr : Nat) : ∀ m t,
    chainFrom v ctr t m (chainCV v ctr t) = chainCV v ctr (t + m + 1) := by
  intro m
  induction m with
  | zero => intro t; rfl
  | succ m ih =>
    intro t
    show chainFrom v ctr (t + 1) m (chainCV v ctr (t + 1)) = _
    rw [ih (t + 1), show t + 1 + m + 1 = t + (m + 1) + 1 by ring]

theorem word_block (v t i : Nat) (hi : 16 * t + i < 256) :
    Swar.word ((v % 2 ^ 8192) >>> (512 * t)) i = Swar.word v (16 * t + i) := by
  rw [show Swar.word ((v % 2 ^ 8192) >>> (512 * t)) i = Swar.word (v % 2 ^ 8192) (16 * t + i) by
    simp only [Swar.word, Nat.shiftRight_eq', ← Nat.shiftRight_add]; congr 2; ring]
  exact Swar.word_mod_two_pow (by omega)

theorem blockOf_toNat (v t : Nat) {i : Nat} (hi : i < 16) :
    (blockOf v t)[i].toNat = Swar.word v (16 * t + i) := by
  simp only [blockOf, Vector.getElem_ofFn]
  exact toNat_ofNat_word _ _

theorem compress_block (cv : CV) (v ctr t : Nat) (blk f : Nat) (hf : f < 2 ^ 32)
    (hblk : ∀ i < 16, Swar.word blk i = Swar.word v (16 * t + i)) :
    Swar.compressNat (CV.toO256 cv).toNat blk ctr 64 f =
      (CV.toO256 (compress32 ⟨cv, blockOf v t, UInt64.ofNat ctr, 64, UInt32.ofNat f⟩)).toNat := by
  apply Swar.compressNat_eq_of_words
  · intro i hi; exact Swar.word_toO256 cv hi
  · intro i hi; rw [hblk i hi, blockOf_toNat v t hi]
  · simp
  · rfl
  · rw [UInt32.toNat_ofNat_of_lt' hf, Nat.mod_eq_of_lt hf]

theorem chunkChainNat_chainFrom (v ctr : Nat) : ∀ m t (cv : CV), m + t = 15 →
    Swar.chunkChainNat false ctr m (decide (t = 0)) (CV.toO256 cv).toNat (64 * (m + 1))
        ((v % 2 ^ 8192) >>> (512 * t)) =
      (CV.toO256 (chainFrom v ctr t m cv)).toNat := by
  intro m
  induction m with
  | zero =>
    intro t cv h
    obtain rfl : t = 15 := by omega
    show Swar.compressNat (CV.toO256 cv).toNat ((v % 2 ^ 8192) >>> (512 * 15)) ctr 64 2 = _
    rw [compress_block cv v ctr 15 _ 2 (by decide) (fun i hi => word_block v 15 i (by omega))]
    rfl
  | succ m ih =>
    intro t cv h
    simp only [Swar.chunkChainNat, chainFrom]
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
theorem chainCV_toNat (v ctr : Nat) :
    (CV.toO256 (chainCV v ctr 16)).toNat = Swar.chunkOutputNat false ctr 1024 v := by
  rw [← chainFrom_chainCV v ctr 15 0, show chainCV v ctr 0 = iv from rfl]
  have := chunkChainNat_chainFrom v ctr 15 0 iv (by decide)
  simp only [Nat.mul_zero, Nat.shiftRight_zero] at this
  rw [← this]
  rfl

/-! ## The tree over chunks -/

theorem leafRows_node (q first : Nat) (vals : List Nat) (hlen : vals.length = 2 ^ q) :
    leafRows q first vals =
      cvRowsW (2 ^ q) (fun s => node (fun j => chainCV vals[j]! (first + j) 16) 0 (brev q s)) := by
  rw [leafRows_eq q first vals hlen]
  apply cvRowsW_congr; intro s _
  simp only [node, perfect, Nat.pow_zero, Nat.mul_one]

theorem perfect_chunks (q first : Nat) (vals : List Nat) (off : Nat) :
    perfect (fun j => chainCV vals[j]! (first + j) 16) q off =
      perfect (fun j => Swar.cvOfNat (Swar.chunkOutputNat false (first + j) 1024 vals[j]!)) q off := by
  have h : (fun j => chainCV vals[j]! (first + j) 16) =
      (fun j => Swar.cvOfNat (Swar.chunkOutputNat false (first + j) 1024 vals[j]!)) :=
    funext fun j => by rw [← chainCV_toNat, Swar.cvOfNat_toO256]
  rw [h]

theorem chunkOutputNat_lt (ctr v : Nat) : Swar.chunkOutputNat false ctr 1024 v < 2 ^ 256 := by
  rw [← chainCV_toNat]; exact (CV.toO256 _).isLt

theorem tree_eq_perfectNat (q first : Nat) (vals : List Nat) (hlen : vals.length = 2 ^ q) :
    tree false q first vals =
      perfectNat (fun j => Swar.chunkOutputNat false (first + j) 1024 vals[j]!) q 0 := by
  unfold tree reduce
  rw [leafRows_node q first vals hlen]
  have := levels_false (fun j => chainCV vals[j]! (first + j) 16) q 0
  simp only [levels] at this
  rw [this, pack_cvRowsW, perfectNat_eq _ (fun j => chunkOutputNat_lt _ _)]
  simp only [Nat.zero_add, node, Nat.zero_mul]
  rw [perfect_chunks]

theorem tree_root_eq_parentNat (q first : Nat) (vals : List Nat) (hlen : vals.length = 2 ^ (q + 1)) :
    tree true (q + 1) first vals =
      Swar.parentNat true (perfectNat (fun j => Swar.chunkOutputNat false (first + j) 1024 vals[j]!) q 0)
        (perfectNat (fun j => Swar.chunkOutputNat false (first + j) 1024 vals[j]!) q (2 ^ q)) := by
  unfold tree reduce
  rw [leafRows_node (q + 1) first vals hlen]
  have := levels_true (fun j => chainCV vals[j]! (first + j) 16) q 0
  simp only [levels] at this
  rw [this, pack_cvRowsW, perfectNat_eq _ (fun j => chunkOutputNat_lt _ _),
    perfectNat_eq _ (fun j => chunkOutputNat_lt _ _), Swar.parentNat_eq, O256.toCV_toO256, O256.toCV_toO256]
  simp only [Nat.zero_add, node, Nat.zero_mul, Nat.one_mul]
  rw [perfect_chunks, perfect_chunks]

end Silmaril.Proofs.Crypto.Blake3.Wide

module

public import Silmaril.Crypto.Blake3.Page.Swar.Defs
import Silmaril.Crypto.Blake3.Page.Thms
import Silmaril.Crypto.Blake3.Swar.Thms
import Init.Omega

/-! Proofs for `Silmaril.Crypto.Blake3.Page.Swar.Thms`. -/

set_option exponentiation.threshold 8192

public section

namespace Silmaril.Proofs.Crypto.Blake3.Page.Swar

open Silmaril Silmaril.KBytes Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Swar

theorem shiftRight_eq (m n : Nat) : Nat.shiftRight m n = m / 2 ^ n := Nat.shiftRight_eq_div_pow m n

/-- `k + 1` non-final steps of `chunkChainNat` are `stepsNat`. -/
theorem chunkChainNat_steps (root : Bool) (chunk more : Nat) : ∀ (k : Nat) (first : Bool) (cv len val : Nat),
    64 * (k + 1) ≤ len →
    chunkChainNat root chunk (k + 1 + more) first cv len val =
      chunkChainNat root chunk more false (stepsNat chunk (k + 1) first cv val) (len - 64 * (k + 1))
        (Nat.shiftRight val (512 * (k + 1)))
  | 0, first, cv, len, val, enough => by
    rw [Nat.zero_add, Nat.add_comm 1 more, chunkChainNat, stepsNat, stepsNat,
      show Nat.min len 64 = 64 from Nat.min_eq_right (by omega)]
    rfl
  | k + 1, first, cv, len, val, enough => by
    rw [show k + 1 + 1 + more = (k + 1 + more) + 1 by omega, chunkChainNat,
      show Nat.min len 64 = 64 from Nat.min_eq_right (by omega),
      chunkChainNat_steps root chunk more k false _ (Nat.sub len 64) _ (by show _ ≤ len - 64; omega)]
    have hs : stepsNat chunk (k + 1 + 1) first cv val = stepsNat chunk (k + 1) false
        (compressNat cv (Nat.mod val (2 ^ 512)) chunk 64 (if first then 1 else 0)) (Nat.shiftRight val 512) :=
      stepsNat.eq_2 ..
    have hl : Nat.sub len 64 - 64 * (k + 1) = len - 64 * (k + 1 + 1) := by
      show len - 64 - _ = _; omega
    have hv : Nat.shiftRight (Nat.shiftRight val 512) (512 * (k + 1)) =
        Nat.shiftRight val (512 * (k + 1 + 1)) := by
      rw [shiftRight_eq, shiftRight_eq, shiftRight_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show 512 + 512 * (k + 1) = 512 * (k + 1 + 1) by omega]
    rw [hs, hl, hv]

/-- `stepsNat k` reads only the low `512 k` bits. -/
theorem stepsNat_mod (chunk : Nat) : ∀ (k : Nat) (first : Bool) (cv val : Nat),
    stepsNat chunk k first cv (val % 2 ^ (512 * k)) = stepsNat chunk k first cv val
  | 0, _, _, _ => rfl
  | k + 1, first, cv, val => by
    have low : Nat.mod (val % 2 ^ (512 * (k + 1))) (2 ^ 512) = Nat.mod val (2 ^ 512) :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    have high : Nat.shiftRight (val % 2 ^ (512 * (k + 1))) 512 % 2 ^ (512 * k) =
        Nat.shiftRight val 512 % 2 ^ (512 * k) := by
      rw [shiftRight_eq, shiftRight_eq, show 512 * (k + 1) = 512 + 512 * k by omega, Nat.pow_add,
        Nat.mod_mul_right_div_self, Nat.mod_mod]
    simp only [stepsNat]
    rw [low, ← stepsNat_mod chunk k false _ (Nat.shiftRight (val % 2 ^ (512 * (k + 1))) 512), high,
      stepsNat_mod]

theorem toNat_mod (page : Blake3Page) : page.toNat % 2 ^ 4096 = page.first.val := by
  rw [Blake3Page.toNat, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt page.first.isLt]

theorem toNat_shiftRight (page : Blake3Page) : Nat.shiftRight page.toNat 4096 = page.second.val := by
  rw [shiftRight_eq, Blake3Page.toNat, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt page.first.isLt, Nat.zero_add]

/-- The two-sector path is `chunkOutputNat` on the page's number. -/
theorem pageOutputNat_eq_chunkOutputNat (root : Bool) (chunk : Nat) (page : Blake3Page) :
    pageOutputNat root chunk page = chunkOutputNat root chunk 1024 page.toNat := by
  rw [chunkOutputNat, show Nat.mod page.toNat (2 ^ (8 * 1024)) = page.toNat from
    Nat.mod_eq_of_lt (Blake3Page.toNat_lt page), show (1024 - 1) / 64 = 7 + 1 + 7 from rfl,
    chunkChainNat_steps root chunk 7 7 true ivNat 1024 page.toNat (by decide),
    ← stepsNat_mod chunk (7 + 1) true ivNat page.toNat, show 512 * (7 + 1) = 4096 from rfl, toNat_mod,
    toNat_shiftRight]
  rfl

theorem pageOutputNat_eq (root : Bool) (chunk : Nat) (page : Blake3Page) :
    pageOutputNat root chunk page = (CV.toO256 (chunkOutput compress32 root ⟨chunk, page.toListLE⟩)).toNat := by
  rw [pageOutputNat_eq_chunkOutputNat, chunkOutputNat_unpack, Blake3Page.toListLE_eq_unpack]

theorem ofNat_toO256 (cv : CV) : BitVec.ofNat 256 (CV.toO256 cv).toNat = CV.toO256 cv := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem outputNat_eq (root : Bool) (c : PageChunk) :
    c.outputNat root = (CV.toO256 (chunkOutput compress32 root c.toChunk)).toNat := by
  unfold PageChunk.outputNat PageChunk.toChunk
  split
  · rename_i full
    rw [pageOutputNat_eq, PageChunk.bytes_of_full c full]
  · rw [chunkOutputNat_unpack, PageChunk.bytes_eq_unpack c (by omega)]

theorem cvSwar_eq (c : PageChunk) : c.cvSwar = c.cv compress32 := by
  rw [PageChunk.cvSwar, outputNat_eq, ofNat_toO256, PageChunk.cv_eq]; rfl

theorem pageTreeCVSwar_eq (tree : BinTree PageChunk) : pageTreeCVSwar tree = pageTreeCV compress32 tree := by
  have leaf : PageChunk.cvSwar = PageChunk.cv compress32 := funext cvSwar_eq
  rw [pageTreeCVSwar, pageTreeCV, leaf, parentCVSwar_eq]

theorem pageTreeRootSwar_eq (tree : BinTree PageChunk) :
    pageTreeRootSwar tree = (pageTreeRoot compress32 tree).toO256 := by
  have leaf : PageChunk.cvSwar = PageChunk.cv compress32 := funext cvSwar_eq
  cases tree with
  | leaf c =>
    simp only [pageTreeRootSwar, pageTreeRoot, BinTree.foldRoot]
    rw [outputNat_eq, ofNat_toO256, PageChunk.output_eq]
  | node left right =>
    simp only [pageTreeRootSwar, pageTreeRoot, BinTree.foldRoot, leaf, parentCVSwar_eq]
    rw [parentNat_eq, ofNat_toO256]

end Silmaril.Proofs.Crypto.Blake3.Page.Swar

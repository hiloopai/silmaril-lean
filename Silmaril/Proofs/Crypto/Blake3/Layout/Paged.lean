module

public import Silmaril.Proofs.Crypto.Blake3.Layout.Span
public import Silmaril.Crypto.Blake3.Page.Paged.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Packed
import Mathlib.Tactic

/-! # Pages of `2 ^ g` chunks: the digest is the specification's

`unpack_chunks`: the bytes of a `2 ^ g`-chunk page are its chunks' bytes, so `PackedLog (g + 10)`
has a lawful `ChunkView`. `hash_eq`: the layout digest is the existing paged digest
`blake3HashSwar` of the same `PagedBytes`, which is `hashFold compress32 x.toBytes`.
-/

set_option exponentiation.threshold 32768

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Layout

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.PackedPage Silmaril.Crypto.Blake3.Layout

theorem unpack_chunks (v : Nat) : ∀ g : Nat,
    KBytes.unpack (1024 * 2 ^ g) v =
      ((List.range (2 ^ g)).map fun j => KBytes.unpack 1024 (v >>> (8192 * j))).flatten
  | 0 => by simp
  | g + 1 => by
    rw [show 1024 * 2 ^ (g + 1) = 1024 * 2 ^ g + 1024 * 2 ^ g by rw [Nat.pow_succ]; ring,
      Base256.unpack_add, unpack_chunks v g, show 2 ^ (g + 1) = 2 ^ g + 2 ^ g by rw [Nat.pow_succ]; ring,
      List.range_add, List.map_append, List.flatten_append, List.map_map,
      unpack_chunks (v / 256 ^ (1024 * 2 ^ g)) g]
    congr 2
    apply List.map_congr_left
    intro j _
    simp only [Function.comp]
    congr 1
    rw [Nat.mul_add, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow v (8192 * 2 ^ g),
      show (256 : Nat) ^ (1024 * 2 ^ g) = 2 ^ (8192 * 2 ^ g) by
        rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_mul]; congr 1; ring]

theorem toListLE_ofNatWrap (v : Nat) :
    (Blake3Page.ofNatWrap v).toListLE = KBytes.unpack 1024 v := by
  rw [Blake3Page.toListLE_eq_unpack, Blake3Page.toNat_ofNatWrap,
    show (2 : Nat) ^ 8192 = 256 ^ 1024 by norm_num, Base256.unpack_mod_pow]

theorem bytes_eq_chunks (g : Nat) (p : PackedLog (g + 10)) :
    PackedNat.toListLE p =
      ((List.range (2 ^ g)).map fun j => (Blake3Page.ofNatWrap (p.val >>> (8192 * j))).toListLE).flatten := by
  simp only [toListLE_ofNatWrap]
  rw [← unpack_chunks p.val g]
  show KBytes.unpack ((8 * 2 ^ (g + 10)) / 8) p.val = _
  congr 1
  rw [Nat.pow_add]; omega

/-- A page of `2 ^ g` chunks as `2 ^ g` BLAKE3 chunks in stream order (chunk `j` is
`val >>> 8192 j`). Scoped to these proofs. -/
scoped instance logChunkView (g : Nat) : ChunkView (PackedLog (g + 10)) (2 ^ (g + 10)) where
  count := 2 ^ g
  chunk p j := Blake3Page.ofNatWrap (p.val >>> (8192 * j))
  width_eq := by rw [Nat.pow_add]; omega
  bytes_eq p := bytes_eq_chunks g p

theorem pagesOutput_lt (g size : Nat) :
    ∀ {n : Nat} (pt : PageTree (PackedLog (g + 10)) n), pagesOutput g size pt < 2 ^ 256
  | _, .empty => Page.Packed.chunkOutputNat_lt _ _ _ _
  | _, .tree t => treeOutput_lt _ _ _ t _

theorem length_toList {α : Type} : ∀ {n : Nat} (pt : PageTree α n), pt.toList.length = n
  | _, .empty => rfl
  | _, .tree t => LBTree.length_leaves t

/-- **Whole page trees.** -/
theorem pages_root (g size : Nat) (L : List Blake3Page) :
    ∀ {n : Nat} (pt : PageTree (PackedLog (g + 10)) n), n = pageCount (2 ^ (g + 10)) size →
    (∀ i < n, ∀ j < 2 ^ g, 1024 * (2 ^ g * i + j) < size →
      L.getD (2 ^ g * i + j) Blake3Page.zero = Blake3Page.ofNatWrap (pt.toList[i]!.val >>> (8192 * j))) →
    pageTreeRootSwar (BinTree.balanced (cf L size) (Silmaril.Crypto.Blake3.chunkCount 1024 size) 0) =
      BitVec.ofNat 256 (pagesOutput g size pt)
  | _, .empty, hn, _ => by
    have hA : 2 ^ (g + 10) = 1024 * 2 ^ g := by rw [Nat.pow_add]; omega
    have hApos := Nat.two_pow_pos g
    have hs : size = 0 := by
      unfold pageCount at hn; rw [hA] at hn
      rcases Nat.eq_zero_or_pos size with h | h
      · exact h
      · exfalso
        have : 1 ≤ (size + 1024 * 2 ^ g - 1) / (1024 * 2 ^ g) :=
          (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
        omega
    subst hs
    rw [show Silmaril.Crypto.Blake3.chunkCount 1024 0 = 1 from rfl,
      BinTree.balanced_of_le_one _ (le_refl 1)]
    show BitVec.ofNat 256 ((cf L 0 0).outputNat true) = BitVec.ofNat 256 (Swar.chunkOutputNat true 0 0 0)
    rw [cf_apply]
    unfold PageChunk.outputNat
    simp only [Nat.mul_zero, Nat.zero_sub, Nat.min_zero, show ¬ (1024 ≤ 0) by decide, ite_false]
    unfold Swar.chunkOutputNat
    have h1 : ∀ v : Nat, Nat.mod v 1 = 0 := fun v => Nat.mod_one v
    simp only [Nat.mul_zero, Nat.pow_zero]
    rw [h1, h1]
  | n, .tree t, hn, hL => by
    have hA : 2 ^ (g + 10) = 1024 * 2 ^ g := by rw [Nat.pow_add]; omega
    have hApos := Nat.two_pow_pos g
    have hnpos : 0 < n := by
      have := LBTree.length_leaves t
      cases t with
      | leaf _ => decide
      | node many _ _ => omega
    unfold pageCount at hn; rw [hA] at hn
    have hpos : 0 < size := by
      rcases Nat.eq_zero_or_pos size with h | h
      · rw [h] at hn
        rw [show (0 + 1024 * 2 ^ g - 1) / (1024 * 2 ^ g) = 0 from
          Nat.div_eq_of_lt (by omega)] at hn
        omega
      · exact h
    have hlo : 1024 * (2 ^ g * (n - 1)) < size := by
      have h1 := (Nat.le_div_iff_mul_le (k := 1024 * 2 ^ g) (by positivity)).1 (le_of_eq hn)
      have e : n * (1024 * 2 ^ g) = 1024 * (2 ^ g * (n - 1)) + 1024 * 2 ^ g := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega
    have hhi : size ≤ 1024 * (2 ^ g * n) := by
      have h1 := Nat.lt_div_mul_add (a := size + 1024 * 2 ^ g - 1) (b := 1024 * 2 ^ g) (by positivity)
      rw [← hn] at h1
      have e : n * (1024 * 2 ^ g) = 1024 * (2 ^ g * n) := by ring
      omega
    have hcnt : Silmaril.Crypto.Blake3.chunkCount 1024 size = min (2 ^ g * n) (pageCount 1024 size) := by
      unfold Silmaril.Crypto.Blake3.chunkCount pageCount; omega
    rw [hcnt]
    exact tree_root L size g t hlo hL

/-- **The layout digest is the existing paged digest.** -/
theorem hash_eq_blake3HashSwar (g : Nat) (x : PagedBytes (PackedLog (g + 10))) :
    Layout.hash g x = x.blake3HashSwar := by
  unfold Layout.hash PagedBytes.blake3HashSwar PagedInput.hashSwar
  rw [← Page.Packed.digestBytes_eq_unpack (pagesOutput_lt _ _ _)]
  congr 2
  symm
  show pageTreeRootSwar (BinTree.balanced (cf (x.blake3Chunks.take (pageCount 1024 x.size)) x.size)
    (Silmaril.Crypto.Blake3.chunkCount 1024 x.size) 0) = _
  refine pages_root g x.size _ x.pages rfl (fun i hi j hj hj' => ?_)
  rw [getD_take_of_lt _ (by unfold pageCount; omega)]
  unfold PagedBytes.blake3Chunks PagedBytes.pageList
  rw [getD_flatMap_uniform _ (2 ^ g) (fun _ => by simp [ChunkView.count]) _ _ i j
      (by rw [length_toList]; exact hi) hj]
  rw [show ChunkView.count (PackedLog (g + 10)) = 2 ^ g from rfl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]
  rfl

/-- **The layout digest is the specification's.** -/
theorem hash_eq_hashFold (g : Nat) (x : PagedBytes (PackedLog (g + 10))) :
    Layout.hash g x = hashFold compress32 x.toBytes := by
  rw [hash_eq_blake3HashSwar, PagedBytes.blake3HashSwar_eq]

end Silmaril.Proofs.Crypto.Blake3.Layout

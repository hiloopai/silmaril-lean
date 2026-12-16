module

public import Silmaril.SSA.Refinement.UniformSwap.Entry.Defs

/-!
# Finite fresh reserves from transpositions

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Proofs

theorem swap_entry (H : Square M sem J J' sd c c' τ) {x : A} {p : Part 𝔸 W Fml}
    (hx : (x, p) ∈ J) {D : Finset 𝔸} (hd : sd ∪ supp x ∪ supp p ⊆ D) {a b : 𝔸}
    (ha : a ∉ sd ∪ supp (τ x) ∪ supp p) (hb : b ∉ D) :
    let y := FinPerm.swap a b • x
    (y, p) ∈ J ∧ τ y = τ x ∧ supp y ⊆ insert b ((supp x).erase a) := by
  let π := FinPerm.swap a b
  obtain ⟨⟨hs, hu⟩, hp⟩ := (Finset.union_subset_iff.trans
    (and_congr Finset.union_subset_iff Iff.rfl)).mp hd
  have hv : supp (τ x) ⊆ D := supp_subset (H.hτs.apply_of hs (supports_iff_supp.mpr hu))
  have fix : ∀ k ∈ sd ∪ supp (τ x) ∪ supp p, π k = k := by
    intro k hk
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hk))
      (fun e => hb (e ▸ Finset.union_subset (Finset.union_subset hs hv) hp hk))
  have fs : ∀ k ∈ sd, π k = k := fun k h => fix k (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have fp : π • p = p := smul_eq_of_fixes_supp fun k h => fix k (Finset.mem_union_right _ h)
  have fv : π • τ x = τ x := smul_eq_of_fixes_supp fun k h =>
    fix k (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  refine ⟨fp ▸ H.stable π fs x p hx, (H.hτs π fs x).symm.trans fv, ?_⟩
  rw [supp_smul]
  intro k hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
  change π j ∈ _
  by_cases h : j = a
  · subst j
    rw [show π a = b from FinPerm.swap_apply_left a b]
    exact Finset.mem_insert_self _ _
  · rw [show π j = j from FinPerm.swap_apply_of_ne_of_ne h (fun e => hb (e ▸ hu hj))]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hj⟩)

private theorem avoid (H : Square M sem J J' sd c c' τ) (step : Swaps M sem J sd c τ)
    (F : Finset 𝔸) (x : A) (p : Part 𝔸 W Fml) (hx : (x, p) ∈ J) (D : Finset 𝔸)
    (hd : sd ∪ supp x ∪ supp p ⊆ D) (hf : F ⊆ D) (hF : Disjoint F (sd ∪ supp (τ x) ∪ supp p)) :
    ∃ R : Finset 𝔸, ∃ y, Disjoint R D ∧ (y, p) ∈ J ∧ τ y = τ x ∧
      supp y ⊆ (supp x \ F) ∪ R ∧ LeRev M sem (D ∪ R) (Tree.dagger c x) (Tree.dagger c y) p := by
  induction F using Finset.induction_on generalizing D x with
  | empty =>
    refine ⟨∅, x, by simp, hx, rfl, by simp, ?_⟩
    rw [Finset.union_empty]
    obtain ⟨⟨hs, hu⟩, hp⟩ := (Finset.union_subset_iff.trans
      (and_congr Finset.union_subset_iff Iff.rfl)).mp hd
    exact LeSRev.refl (Machine.SafeDRev.dagger H.hcs H.hc hs
      (supports_ret_selfD16 (supports_iff_supp.mpr hu)) ⟨hx, hp⟩)
  | @insert a F ha ih =>
    obtain ⟨ad, fd⟩ := Finset.insert_subset_iff.mp hf
    obtain ⟨ap, fp⟩ := Finset.disjoint_insert_left.mp hF
    by_cases ax : a ∈ supp x
    · obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset D
      let w := FinPerm.swap a b • x
      obtain ⟨hw, he, hs⟩ := swap_entry H hx hd ap hb
      have wa : sd ∪ supp w ∪ supp p ⊆ insert b D := by
        intro i hi
        simp only [Finset.mem_union] at hi
        rcases hi with (hi | hi) | hi
        · exact Finset.mem_insert_of_mem (hd (by simp [hi]))
        · rcases Finset.mem_insert.mp (hs hi) with rfl | h
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hd (by simp [Finset.mem_of_mem_erase h]))
        · exact Finset.mem_insert_of_mem (hd (by simp [hi]))
      obtain ⟨R, y, hR, hy, e, h, le⟩ :=
        ih w hw (insert b D) wa (fd.trans (Finset.subset_insert _ _)) (by rw [he]; exact fp)
      refine ⟨insert b R, y, Finset.disjoint_insert_left.mpr ⟨hb,
        hR.mono_right (Finset.subset_insert _ _)⟩, hy, e.trans he, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp (h hi) with hi | hi
        · obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
          rcases Finset.mem_insert.mp (hs hi) with rfl | h'
          · simp
          · obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp h'
            simp [hi', hne, hn]
        · simp [hi]
      · rw [Finset.union_insert, ← Finset.insert_union]
        exact ((step x p hx D hd a ax ap b hb).mono Finset.subset_union_left).trans le
    · obtain ⟨R, y, hR, hy, e, h, le⟩ := ih x hx D hd fd fp
      refine ⟨R, y, hR, hy, e, ?_, le⟩
      intro i hi
      rcases Finset.mem_union.mp (h hi) with hi | hi
      · obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
        have ne : i ≠ a := fun e => ax (e ▸ hi)
        simp [hi, ne, hn]
      · simp [hi]

theorem freshens (H : Square M sem J J' sd c c' τ) (step : Swaps M sem J sd c τ) :
    Freshens M sem J sd c τ := by
  intro x p hx D hd
  let V := sd ∪ supp (τ x) ∪ supp p
  obtain ⟨R, y, hR, hy, he, hs, le⟩ := avoid H step (D \ V) x p hx D hd Finset.sdiff_subset
    (Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)
  refine ⟨R, y, hR, hy, he, hs.trans (Finset.union_subset_union_left ?_), le⟩
  intro a h
  obtain ⟨ha, hv⟩ := Finset.mem_sdiff.mp h
  exact Classical.byContradiction fun hn => hv (Finset.mem_sdiff.mpr ⟨hd (by simp [ha]), hn⟩)

end Proofs

end SSA.Pool.UniformSwap

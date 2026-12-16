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

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {q : E.Q} {t : 𝔸} {z : Signal}

private theorem avoid (H : Square M sem J J' sd c c' τ) (step : NoIsolation M sem J sd c τ)
    (F : Finset 𝔸) (x : A) (p : Part 𝔸 W Fml) (hx : (x, p) ∈ J) (D : Finset 𝔸)
    (hd : sd ∪ supp x ∪ supp p ⊆ D) (hf : F ⊆ D) (hF : Disjoint F (sd ∪ supp (τ x) ∪ supp p))
    (σ : Cfg 𝔸 S W Fml Y) (known : Known E D σ q) (good : GoodRev M sem D σ (E.part q))
    (ready : σ.pool.val t = some (Tree.dagger c x, p)) (ok : z.holds M sem E q D σ) :
    ∃ R : Finset 𝔸, ∃ y, Disjoint R D ∧ (y, p) ∈ J ∧ τ y = τ x ∧
      supp y ⊆ (supp x \ F) ∪ R ∧ z.holds M sem E q (D ∪ R) (σ.setThr t (Tree.dagger c y) p) := by
  induction F using Finset.induction_on generalizing D x σ with
  | empty =>
    refine ⟨∅, x, by simp, hx, rfl, by simp, ?_⟩
    rw [Finset.union_empty, Cfg.setThr_self ready]
    exact ok
  | @insert a F ha ih =>
    obtain ⟨ad, fd⟩ := Finset.insert_subset_iff.mp hf
    obtain ⟨ap, fp⟩ := Finset.disjoint_insert_left.mp hF
    by_cases ax : a ∈ supp x
    · have can : ∃ b ∉ D, z.holds M sem E q (insert b D) (σ.setThr t (Tree.dagger c (FinPerm.swap a b • x)) p) := by
        by_contra! no
        exact step x p hx a ax ap ⟨E, inferInstance, q, t, D, σ, z, hd, known, good, ready, ok, no⟩
      obtain ⟨b, hb, yes⟩ := can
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
      obtain ⟨⟨hsd, hw'⟩, hp⟩ := (Finset.union_subset_iff.trans
        (and_congr Finset.union_subset_iff Iff.rfl)).mp wa
      have safe := Machine.SafeDRev.dagger H.hcs H.hc hsd
        (supports_ret_selfD16 (supports_iff_supp.mpr hw')) ⟨hw, hp⟩
      have inc := Finset.subset_insert b D
      obtain ⟨R, y, hR, hy, e, h, win⟩ :=
        ih w hw (insert b D) wa (fd.trans (Finset.subset_insert _ _)) (by rw [he]; exact fp)
          (σ.setThr t (Tree.dagger c w) p) ((known.mono inc).setThr ready safe.supports)
          (GoodRev.setThr (good.mono inc) ready safe (Finset.Subset.refl _) (stopOk_empty _))
          (FMap.val_insert_self _ _ _) yes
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
        rw [Cfg.setThr_setThr] at win
        exact win
    · obtain ⟨R, y, hR, hy, e, h, le⟩ := ih x hx D hd fd fp σ known good ready ok
      refine ⟨R, y, hR, hy, e, ?_, le⟩
      intro i hi
      rcases Finset.mem_union.mp (h hi) with hi | hi
      · obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
        have ne : i ≠ a := fun e => ax (e ▸ hi)
        simp [hi, ne, hn]
      · simp [hi]

theorem reserve_at (H : Square M sem J J' sd c c' τ) (step : NoIsolation M sem J sd c τ)
    {x : A} {p : Part 𝔸 W Fml} (hx : (x, p) ∈ J) {D : Finset 𝔸} (hd : sd ∪ supp x ∪ supp p ⊆ D)
    {σ : Cfg 𝔸 S W Fml Y} (known : Known E D σ q) (good : GoodRev M sem D σ (E.part q))
    (ready : σ.pool.val t = some (Tree.dagger c x, p)) (ok : z.holds M sem E q D σ) :
    ∃ R : Finset 𝔸, ∃ y, Disjoint R D ∧ (y, p) ∈ J ∧ τ y = τ x ∧
      supp y ⊆ sd ∪ supp (τ x) ∪ supp p ∪ R ∧ z.holds M sem E q (D ∪ R) (σ.setThr t (Tree.dagger c y) p) := by
  let V := sd ∪ supp (τ x) ∪ supp p
  obtain ⟨R, y, hR, hy, he, hs, le⟩ := avoid H step (D \ V) x p hx D hd Finset.sdiff_subset
    (Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2) σ known good ready ok
  refine ⟨R, y, hR, hy, he, hs.trans (Finset.union_subset_union_left ?_), le⟩
  intro a h
  obtain ⟨ha, hv⟩ := Finset.mem_sdiff.mp h
  exact Classical.byContradiction fun hn => hv (Finset.mem_sdiff.mpr ⟨hd (by simp [ha]), hn⟩)

theorem signal_pad (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm 𝔸) (f : Fml) (p : Part 𝔸 W Fml), p ∈ sem f → π • p ∈ sem (π • f))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} (known : Known E D σ q) (yes : z.holds M sem E q D σ) (b : 𝔸) :
    z.holds M sem E q (insert b D) σ := by
  have more := more_sim hw he hs known.env {b}
  have rel : MoreRel E D {b} (D, σ, q) (insert b D, σ, q) := by
    refine ⟨Finset.Subset.refl _, known, 1, fun _ _ => rfl, ?_⟩
    change (insert b D, σ, q) = (D.map (1 : FinPerm 𝔸).toEmbedding ∪ {b}, (1 : FinPerm 𝔸) • σ, (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul, Finset.union_singleton]
  cases z with
  | marked => exact more.inf rel yes
  | autonomous => exact ⟨yes.1, more.div rel yes.2⟩

theorem noIsolation (H : Square M sem J J' sd c c' τ) (step : Swaps M sem J sd c τ) :
    NoIsolation M sem J sd c τ := by
  rintro x p hx a ax privateName ⟨E, act, q, t, D, σ, z, hd, known, good, ht, yes, no⟩
  let _ := act
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset D
  have le := step x p hx D hd a ax privateName b hb
  have sub := Finset.subset_insert b D
  have cmp := LeRev.poolLe H.hW H.hM H.hE H.hI H.hsem le (Finset.Subset.refl _) ht
    (known.mono sub) (good.mono sub)
  have yes' := signal_pad H.hW H.hE H.hsem known yes b
  apply no b hb
  cases z with
  | marked => exact cmp.infs yes'
  | autonomous =>
    obtain ⟨Z, ρ, h, d'⟩ := cmp.divAt q ⟨insert b D, σ, Sys.Reach.refl _, yes'.2⟩
    have dv : DivF M sem E (· = q) (insert b D, σ.setThr t (Tree.dagger c (FinPerm.swap a b • x)) p, q) :=
      ⟨_, h, rfl, d'⟩
    exact ⟨yes.1, DivF.div (fun _ he => he.symm ▸ yes.1) dv rfl⟩

end Proofs

end SSA.Pool.UniformSwap

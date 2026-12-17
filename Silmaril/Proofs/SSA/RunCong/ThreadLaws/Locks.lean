module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Common
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawNewlockR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawJoinR.Thms

/-!
Adaptations of Krishnaswami’s PoolLawNewlock, PoolLawReleaseR and PoolLawJoinR.
The current instruction suffices to find the lock invariant or join handles.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

variable {t a b ℓ : 𝔸} {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

private theorem nd_sreach_head {D₀ D : Finset 𝔸}
    (hs : RunHead M sem D₀ (newlockN R fun ℓ => destroyN ℓ r) p)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) := by
  obtain ⟨z, hF⟩ := hF
  obtain ⟨hP, pR, p₀, hpR, hj, -⟩ := hs.newlock R _ rfl
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ T.lk.dom)
  have hl : T.lk.val ℓ = none :=
    FMap.not_mem_dom_iff.1 fun h => hℓ (Finset.mem_union_right _ h)
  have hz : ℓ ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.2 (by
    have hc : z.2.2.1.val ℓ = (T.lk.val ℓ).map fun e => LCell.full e.2.isHeld e.1 :=
      hF.agree.cells ℓ
    rw [hl] at hc
    exact hc)
  have ht : (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg 𝔸 S W Fml X).pool.val t =
      some (newlockN R fun ℓ => destroyN ℓ r, p) := FMap.val_single_self _ _
  obtain ⟨Er, -, hpE⟩ := Cfg.take_thr hF.prod ht
  obtain ⟨E', -, hp₀⟩ := join_assoc (join_comm hj) hpE
  obtain ⟨p₁, hj', -⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz)
  have hstep1 := Step.newlock (M := M) (g := E.part q) ht
    (TAct.newlock (sem := sem) (T := T) ℓ R pR hP hl hpR hj hj')
  have e1 := EStep.mk (D := D) hF hstep1 (Finset.disjoint_singleton_left.2 fun h =>
    hℓ (Finset.mem_union_left _ h))
  obtain ⟨z₁, hF₁⟩ := hstep1.fits ⟨z, hF⟩
  rw [show (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg 𝔸 S W Fml X) =
    ⟨T, FMap.single t (newlockN R fun ℓ => destroyN ℓ r, p), tokOne t o, FMap.empty, emp⟩ from rfl,
    one_setThr] at hF₁ e1
  have hstep2 := Step.destroy (M := M) (g := E.part q)
    (σ := (⟨T.lkIns ℓ (R, .free pR), FMap.single t (destroyN ℓ r, p₁), tokOne t o, FMap.empty,
      emp⟩ :
      Cfg 𝔸 S W Fml X)) (FMap.val_single_self _ _)
    (TAct.destroy (sem := sem) ℓ R pR hj' (FMap.val_insert_self _ _ _) (join_comm hj))
  have e2 := EStep.mk (D := D ∪ {ℓ} ∪ supp z.1) hF₁ hstep2 (Finset.disjoint_empty_left _)
  rw [one_setThr, Tbl.lkDel_lkIns hl] at e2
  exact ⟨_, Finset.subset_union_left.trans (Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)),
    (Relation.ReflTransGen.single e1).tail e2⟩

theorem RunLaw.acquire_release (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {R : Fml} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hs : ValidRuns M sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p := by
  refine ⟨RunLaw.of_valid_pools hW hs hs' fun E _ D₁ q t T o _ hSt hK hK' hv hv' => ?_,
    RunLaw.of_valid_pools hW hs' hs fun E _ D₁ q t T o _ hSt hK hK' hv hv' => ?_⟩
  · exact PoolLeR.of_isim hW ar_isim (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hfull hGu hKv hne hd)
      (ARRel.start (sem := sem) (E := E) (t := t) (ℓ := ℓ) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))
      hK hK' hv.sound hv'.sound
  · obtain ⟨D₂, hD₂, hr⟩ := ar_sreach (D := D₁) hfull hv'.sound.here.fits
    exact PoolLeR.of_sreach hW hE hsem hK hK' hD₂ hr

theorem RunLaw.newlock_destroy (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸}
    (hs : ValidRuns M sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p := by
  refine ⟨RunLaw.of_valid_pools hW hs hs' fun E _ D₁ q t T o _ hSt hK hK' hv hv' => ?_,
    RunLaw.of_valid_pools hW hs' hs fun E _ D₁ q t T o _ hSt hK hK' hv hv' => ?_⟩
  · exact PoolLeR.of_isim hW nd_isim (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (NDRel.start (E := E) (t := t) (R := R) (r := r) (p := p) (T := T) (tk := tokOne t o)
        (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)) hK hK' hv.sound hv'.sound
  · obtain ⟨D₂, hD₂, hr⟩ := nd_sreach_head (D := D₁)
      (hv'.sound.runHead (FMap.val_single_self _ _)) hv'.sound.here.fits
    exact PoolLeR.of_sreach hW hE hsem hK hK' hD₂ hr

theorem RunLaw.join_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸}
    (hs : ValidRuns M sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    LeR M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p := by
  refine RunLaw.of_valid_pools hW hs hs' fun E _ D₁ q t T o _ hSt hK hK' hv hv' => ?_
  obtain ⟨Qa, pa, hja, -⟩ := (hv.sound.runHead (FMap.val_single_self _ _)).join a _ rfl
  obtain ⟨Qb, pb, hjb, -⟩ := (hv'.sound.runHead (FMap.val_single_self _ _)).join b _ rfl
  exact PoolLeR.of_isim hW (jj_isim hSt.env.fresh ⟨Qb, pb, hjb⟩) (fun _ _ _ h => h.same)
        (fun _ _ _ h hGu hGv hKu hKv hne hd => h.dead hW hE hsem hGu hGv hKu hKv hne hd)
        (JJRel.start (sem := sem) (E := E) (t := t) (a := a) (b := b) (r := r) (p := p) (T := T)
          (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
          (hSt.part (mem_supp_of_hdl hja))) hK hK' hv.sound hv'.sound

end SSA.Pool

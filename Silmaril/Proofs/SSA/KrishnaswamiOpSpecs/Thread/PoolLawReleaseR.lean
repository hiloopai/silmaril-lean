module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawReleaseR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t ℓ : 𝔸}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem ARRel.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R : Fml} {p₀ : Part 𝔸 W Fml} (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : ARRel sem E t ℓ r p n u v)
    (hG : Sound M sem E u) (hK' : Known E v.1 v.2.1 v.2.2) (hne : u.2.1.pool.dom ≠ ∅)
    (hd : (sys M sem E).Dead u) :
    ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v' := by
  cases h with
  | start hD =>
    obtain ⟨z, hF, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | join hc _ => cases Tree.node_act_inj hc
    | acquire hc hheld =>
      cases Tree.node_act_inj hc
      obtain ⟨Er, -, hpE⟩ := Cfg.take_thr hF.prod (FMap.val_single_self _ _)
      obtain ⟨rℓ, hl⟩ := free_of_full hF.agree hfull hpE
      cases (Prod.mk.inj (Option.some.inj (hl.symm.trans hheld))).2
  | mid hD hT hH =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | join hc _ => cases Tree.node_act_inj hc
    | acquire hc _ => cases Tree.node_act_inj hc
  | done h1 h2 =>
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (σ, q) from h2)
    exact ⟨_, Relation.ReflTransGen.refl, hne, dead_names hW hE hsem hK' hd⟩

theorem EquivR.proof_acquire_release (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸} {R : Fml} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p := by
  have e := EquivSRev.acquire_release hW hE hsem hfull hs hs'
  refine ⟨LeR.of_leS_pools hW hSp e.1 fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_leS_pools hW hSp e.2 fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · exact stuck_of_isim hW ar_isim (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.proof_dead hW hE hsem hfull hGu hKv hne hd)
      (ARRel.start (sem := sem) (E := E) (t := t) (ℓ := ℓ) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))
      hK hK' hG hG'
  · obtain ⟨D₂, hD₂, hr⟩ := ar_sreach (D := D₁) hfull (fits_one_iff.1 hF)
    exact stuck_of_sreach hW hE hsem hK hK' hD₂ hr

end Pool

end SSA

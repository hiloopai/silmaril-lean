module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawNewlockR.lean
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

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {R : Fml}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem NDRel.proof_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : NDRel E t R r p n u v)
    (hG : Sound M sem E u) (hK' : Known E v.1 v.2.1 v.2.2) (hne : u.2.1.pool.dom ≠ ∅)
    (hd : (sys M sem E).Dead u) :
    ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v' := by
  cases h with
  | start hD =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    cases hw with
    | act hc _ _ => cases Tree.node_act_inj hc
    | join hc _ => cases Tree.node_act_inj hc
    | acquire hc _ => cases Tree.node_act_inj hc
  | mid hD hT hj hjp =>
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

theorem EquivR.proof_newlock_destroy (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p := by
  have e := EquivSRev.newlock_destroy hW hE hsem hs hs'
  refine ⟨LeR.of_leS_pools hW hSp e.1 fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_leS_pools hW hSp e.2 fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · exact stuck_of_isim hW nd_isim (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.proof_dead hW hE hsem hGu hKv hne hd)
      (NDRel.start (E := E) (t := t) (R := R) (r := r) (p := p) (T := T) (tk := tokOne t o)
        (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)) hK hK' hG hG'
  · obtain ⟨D₂, hD₂, hr⟩ := nd_sreachRev (D := D₁) hs (fits_one_iff.1 hF)
    exact stuck_of_sreach hW hE hsem hK hK' hD₂ hr

end Pool

end SSA

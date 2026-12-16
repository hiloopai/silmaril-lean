module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolNoEff.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawNewlockR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRNoEff.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem proof_not_keepsEffAt_poolR_of (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) {π : Pred}
    {X : Type} [Nominal 𝔸 X] {x : X} {c : T.Tr X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X))
    (hs0 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (heq : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.ret x : T.Tr X) p →
      Pool.EquivR I.Mt T.sem (fun _ => ∅) D c (Tree.ret x) p)
    (hnot : ¬ I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Set.univ) (fun _ => ∅) D
      c p) :
    ¬ (EqSem.poolR T hE hI hW1 hL).KeepsEffAt Es π := by
  intro hK
  have hE' := Model.mt_equivariant (I := I) hE
  have hu : Supports (↑D : Set 𝔸) (Set.univ : Set (X × Part 𝔸 W T.Fml)) :=
    fun _ _ => Set.smul_set_univ
  have he : Supports (↑D : Set 𝔸) (∅ : Set (Part 𝔸 W T.Fml)) := fun _ _ => Set.smul_set_empty
  have hs0' : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.ret x : T.Tr X) p :=
    Machine.safeD_retRev hx trivial
  have hs := (hs0.names hE' hW1 T.sem_smul hu he hs0.supports hp).conseq
    (fun _ _ h => h) fun _ _ h => h.1
  have hs' := (hs0'.names hE' hW1 T.sem_smul hu he hx hp).conseq
    (fun _ _ h => h) fun _ _ h => h.1
  exact hnot (hK (Q₀ := Set.univ) (Q₁ := Set.univ) subset_rfl hs0.supports hx hp
    ⟨hs, hs', heq hs0'⟩ (Machine.piSafe_retRev hx ((Es.laws π).ret _ _ _) ⟨trivial, hp⟩))

theorem proof_not_keepsEffAt_poolR (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) {π : Pred}
    (hπ : π ≠ .nb) {X : Type} [Nominal 𝔸 X] (x : X) {R : T.Fml} (hP : Precise T.sem R)
    {pR p₀ p : Part 𝔸 W T.Fml} (hm : pR ∈ T.sem R) (hj : Join pR p₀ p) :
    ¬ (EqSem.poolR T hE hI hW1 hL).KeepsEffAt Es π := by
  let D : Finset 𝔸 := supp p ∪ (supp R ∪ supp x)
  have hp : supp p ⊆ D := Finset.subset_union_left
  have hR : Supports (↑D : Set 𝔸) R := (supp_supports R).mono
    (Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right))
  have hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) :=
    Tree.supports_ret_iff.2 ((supp_supports x).mono
      (Finset.coe_subset.2 (Finset.subset_union_right.trans Finset.subset_union_right)))
  have hs0 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Pool.newlockN R fun ℓ => Pool.destroyN ℓ (Tree.ret x)) p :=
    Pool.safeD_newlock_destroy_ret hP hm hj hR hx
  exact proof_not_keepsEffAt_poolR_of hE hI hW1 hL Es hp hx hs0
    (fun hs0' => Pool.EquivR.newlock_destroy hW1 (Model.mt_equivariant hE) T.sem_smul
      (fun _ _ _ => subset_rfl) hs0 hs0')
    (Machine.not_piSafe_thr (k := .newlock) fun _ hg => hπ hg)

theorem proof_not_keepsEffAt_poolR_acquire (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) (π : Pred)
    {X : Type} [Nominal 𝔸 X] (x : X) {R : T.Fml} (hP : Precise T.sem R) {ℓ : 𝔸}
    {p₀ p : Part 𝔸 W T.Fml} (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p) :
    ¬ (EqSem.poolR T hE hI hW1 hL).KeepsEffAt Es π := by
  let D : Finset 𝔸 := supp p ∪ ({ℓ} ∪ supp x)
  have hp : supp p ⊆ D := Finset.subset_union_left
  have hℓ : ℓ ∈ D :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self ℓ))
  have hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) :=
    Tree.supports_ret_iff.2 ((supp_supports x).mono
      (Finset.coe_subset.2 (Finset.subset_union_right.trans Finset.subset_union_right)))
  have hs0 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Pool.acquireN ℓ (Pool.releaseN ℓ (Tree.ret x))) p :=
    Pool.safeD_acquire_release_ret hP hfull hℓ hx
  exact proof_not_keepsEffAt_poolR_of hE hI hW1 hL Es hp hx hs0
    (fun hs0' => Pool.EquivR.acquire_release hW1 (Model.mt_equivariant hE) T.sem_smul
      (fun _ _ _ => subset_rfl) hfull hs0 hs0')
    (Machine.not_piSafe_thr (k := .acquire) fun _ hg => hg)

end Ref

end SSA.Designated

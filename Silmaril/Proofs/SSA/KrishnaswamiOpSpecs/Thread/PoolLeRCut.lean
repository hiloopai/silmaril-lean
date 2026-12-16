module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Run.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRCut.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

section Bridge

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X}

theorem EquivRet.proof_of_agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : SafeRetRev M sem D (Tree.thrF c) p)
    (hs' : SafeRetRev M sem D (Tree.thrF c') p) (hag : M.AgreeNom D c c' p.1) :
    EquivRet M sem D (Tree.thrF c) (Tree.thrF c') p := by
  have hp1 : supp p.1 ⊆ D :=
    (show supp p.1 ⊆ supp p from supp_prod (𝔸 := 𝔸) p.1 p.2 ▸ Finset.subset_union_left).trans hp
  have hd : FunSupports (↑D : Set 𝔸)
      (fun x : X => (Tree.ret (.inl x) : Tree S.R (Tree.End 𝔸 Fml S X))) :=
    fun π _ x => Tree.smul_ret π _
  have hcut : M.AgreeNom D (Tree.cut (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X))
      (Tree.cut (Tree.thrF c')) p.1 := by
    rw [Tree.cut_thrF, Tree.cut_thrF]
    exact AgreeNom.bind hE hI hW hc hc' hp1 hd hd hag fun x h' _ => AgreeNom.refl _ _ _
  exact EquivR.of_cut hW hE hI hsem hnb
    (hs.validRuns (fun _ _ _ => subset_rfl) fun _ _ _ => subset_rfl)
    (hs'.validRuns (fun _ _ _ => subset_rfl) fun _ _ _ => subset_rfl) hcut

end Bridge

end Pool

end SSA

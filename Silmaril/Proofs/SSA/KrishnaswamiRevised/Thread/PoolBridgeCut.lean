module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBeside.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnframe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeCut.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

theorem LeSRev.proof_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D c' p)
    (href : M.RefNom D (Tree.cut c) (Tree.cut c') p.1) : LeSRev M sem Sp D c c' p :=
  ⟨hs, hs', ShowsLeS.of_cut hW hE hI hsem hc hc' href⟩

theorem EquivSRev.proof_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D c' p)
    (hag : M.AgreeNom D (Tree.cut c) (Tree.cut c') p.1) : EquivSRev M sem Sp D c c' p :=
  ⟨LeSRev.proof_of_cut hW hE hI hsem hc hc' hs hs' (agreeNom_iff.1 hag).1,
    LeSRev.proof_of_cut hW hE hI hsem hc' hc hs' hs (agreeNom_iff.1 hag).2⟩

theorem EquivRev.proof_of_agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : SafeRetRev M sem D (Tree.thrF c) p)
    (hs' : SafeRetRev M sem D (Tree.thrF c') p) (hag : M.AgreeNom D c c' p.1) :
    EquivRev M sem D (Tree.thrF c) (Tree.thrF c') p := by
  have hp1 : supp p.1 ⊆ D :=
    (show supp p.1 ⊆ supp p from supp_prod (𝔸 := 𝔸) p.1 p.2 ▸ Finset.subset_union_left).trans hp
  have hd : FunSupports (↑D : Set 𝔸)
      (fun x : X => (Tree.ret (.inl x) : Tree S.R (Tree.End 𝔸 Fml S X))) :=
    fun π _ x => Tree.smul_ret π _
  have hcut : M.AgreeNom D (Tree.cut (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X))
      (Tree.cut (Tree.thrF c')) p.1 := by
    rw [Tree.cut_thrF, Tree.cut_thrF]
    exact AgreeNom.bind hE hI hW hc hc' hp1 hd hd hag fun x h' _ => AgreeNom.refl _ _ _
  exact EquivSRev.proof_of_cut hW hE hI hsem (Tree.thrF_supports hc) (Tree.thrF_supports hc') hs hs' hcut

end Bridge

end Pool

end SSA

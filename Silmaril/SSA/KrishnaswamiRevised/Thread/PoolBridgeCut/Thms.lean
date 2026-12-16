module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBeside.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnframe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolBridgeCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeCut.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## Refinement of the first segments, and the bridge -/

section Bridge

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- Refinement along frames of the first segments gives `≤`, for two safe trees. -/
theorem LeSRev.of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D c' p)
    (href : M.RefNom D (Tree.cut c) (Tree.cut c') p.1) : LeSRev M sem Sp D c c' p :=
  LeSRev.proof_of_cut hW hE hI hsem hc hc' hs hs' href

/-- Agreement along frames of the first segments gives `≃`, for two safe trees. -/
theorem EquivSRev.of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D c' p)
    (hag : M.AgreeNom D (Tree.cut c) (Tree.cut c') p.1) : EquivSRev M sem Sp D c c' p :=
  EquivSRev.proof_of_cut hW hE hI hsem hc hc' hs hs' hag

/-- **The bridge, (P9) (a).**  Two trees of the model that agree along frames at the state of a
part, knowing a set of names that has the names of the part and supports the trees, and that are
safe as thread trees with the part, show the same as pools. -/
theorem EquivRev.of_agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : SafeRetRev M sem D (Tree.thrF c) p)
    (hs' : SafeRetRev M sem D (Tree.thrF c') p) (hag : M.AgreeNom D c c' p.1) :
    EquivRev M sem D (Tree.thrF c) (Tree.thrF c') p :=
  EquivRev.proof_of_agreeNom hW hE hI hsem hp hc hc' hs hs' hag

end Bridge

end Pool

end SSA

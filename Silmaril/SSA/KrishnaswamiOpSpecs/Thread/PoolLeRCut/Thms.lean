module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Run.Support.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRCut.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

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

/-! ## Refinement of the first segments -/

section Bridge

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X}

/-- **The bridge, (P9) (a), on runs.**  Two trees of the model that agree along frames at the state of
a part, and that are safe as thread trees with the part, are equal on runs as thread trees, if no
action blocks. -/
theorem EquivRet.of_agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : SafeRetRev M sem D (Tree.thrF c) p)
    (hs' : SafeRetRev M sem D (Tree.thrF c') p) (hag : M.AgreeNom D c c' p.1) :
    EquivRet M sem D (Tree.thrF c) (Tree.thrF c') p :=
  EquivRet.proof_of_agreeNom hW hE hI hsem hnb hp hc hc' hs hs' hag

end Bridge

end Pool

end SSA

module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitSeq.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem RoU.proof_safe {c : Tree (thrSigF 𝔸 Fml S).R X} (h : RoU M sem Sp D c p) :
    M.SafeDRev sem (fun _ => Set.univ) Sp D c p := by
  rcases h with ⟨x, hx⟩ | h0
  · exact hx.1.safe
  · exact h0.1.safe

theorem RoU.proof_bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R X} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : RoU M sem (fun _ => ∅) D c p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hk : ∀ x, EquivRev M sem D c (Tree.ret x) p → RoU M sem Sp D (d x) p) :
    RoU M sem Sp D (Tree.bind c d) p := by
  rcases hc with ⟨x, hx⟩ | h0
  · have hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind (Tree.ret x) d) p := by
      rw [Tree.ret_bind]
      exact (hk x hx).proof_safe
    have he := EquivRev.bind_left hW hM hE hI hsem hd hsd hx hs hs'
    rw [Tree.ret_bind] at he
    exact RoU.of_equivS he.symm (hk x hx)
  · have hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
        (Tree.bind (⊥ : Tree (thrSigF 𝔸 Fml S).R Z) d) p := by
      rw [Tree.bot_bind]
      exact Machine.safeD_botRev _ _ _ _
    have he := EquivRev.bind_left hW hM hE hI hsem hd hsd h0 hs hs'
    rw [Tree.bot_bind] at he
    exact Or.inr he

end Pool

end SSA

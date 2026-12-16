module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeTrunc.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolBridgeTrunc

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeTrunc.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- A safe tree cut at a depth is safe: `⊥` is safe, and the cut keeps the nodes. -/
theorem SafeDRev.trunc (k : ℕ) (hs : M.SafeDRev sem Q Sp D c p) :
    M.SafeDRev sem Q Sp D (Tree.trunc k c) p :=
  SafeDRev.proof_trunc k hs

/-- Two trees equal at a type, cut at `k + 1`, are in one unfolding of `≈_T` over the trees equal
at a type cut at `k`: the first segments are those of the trees, with the trees at the thread nodes
cut, and under a thread node the depth is one less. -/
theorem TEqRev.truncF (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hSp : Monotone Sp) (k : ℕ) (h : M.TEqRev sem Q Sp D c c' p) :
    M.TEqFRev sem (TEqTruncRev M sem k) Q Sp D (Tree.trunc (k + 1) c) (Tree.trunc (k + 1) c') p :=
  TEqRev.proof_truncF hE hI hW hQ hSp k h

/-- **Two trees equal at a type, cut at the same depth, are in the order of pools.**  By induction on
the depth: at depth `0` both are `⊥`, and at depth `k + 1` they are in one unfolding of `≈_T` over the
trees at depth `k`, under which the order is closed (`TEqFRev.le`). -/
theorem TEqRev.le_trunc (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (k : ℕ) (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D c c' p) :
    Pool.LeSRev M sem Sp D (Tree.trunc k c) (Tree.trunc k c') p :=
  TEqRev.proof_le_trunc hW hM hE hI hsem k hQ hSp h

end Machine

end SSA

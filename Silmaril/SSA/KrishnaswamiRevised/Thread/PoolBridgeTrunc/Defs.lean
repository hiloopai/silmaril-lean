module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeTrunc.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeUnfold.Thms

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

/-- The trees equal at a type, cut at the depth `k`. -/
def TEqTruncRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (k : ℕ) :
    TEqRel 𝔸 S W Fml X := fun Q Sp D a b p =>
  Monotone Q ∧ ∃ c c', M.TEqRev sem Q Sp D c c' p ∧ a = Tree.trunc k c ∧ b = Tree.trunc k c'

end Machine

end SSA

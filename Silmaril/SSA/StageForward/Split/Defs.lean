module

public import Silmaril.SSA.StageForward.Defs
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyS4Inv.Defs

/-! Move obligations for the split run theorem.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]

variable [Nominal 𝔸 X]

/-- The move half of the transition quantification in Krishnaswami's split run theorem. -/
abbrev Moves (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (fz : Y ⊕ X → Y) (own : W → Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → X) : Prop :=
  ∀ (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] G Rs F Jr,
    SSA.Vf590ad4c.SC.Pool.FwdMoveOk M sem E fz own G Rs F (Sum.map id τ) (Tree.go c) Jr

end SSA.Pool.StageForward

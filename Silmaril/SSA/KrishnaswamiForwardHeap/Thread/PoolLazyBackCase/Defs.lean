module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackCase.lean
   Revision 30ccd958f37d44b101d9d423e986ba6e81917c83. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V30ccd958.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

/-- **A move of the rest layer, given: the invariants of the source.**  The invariants at
`(D, σ, y)`, with the move of the pool beside it, give the invariants at the state after. -/
def BackInvRestAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop)
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g z : Part 𝔸 W Fml)
    (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z)
    (σ₁ : Cfg 𝔸 S W Fml Z) (g₁ : Part 𝔸 W Fml)
    (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E F).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty →
    g.2 = (LzSt.shown y).2 → g₁.2 = (LzSt.shown x₁).2 →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env)

end

end SSA.V30ccd958.SC.Pool

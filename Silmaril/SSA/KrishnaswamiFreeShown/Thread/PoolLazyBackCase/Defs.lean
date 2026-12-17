module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackAux.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackHeap.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyProph.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackCase.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

/-- **A step of a thread of the pool, given**: what `BackStepOk` asks of it.  From a state of the target
in the relation, the target has one move to a state in the relation with the state after the step, a
move of a thread of the liberal environment, which may be marked where the state of `E` is in `F`. -/
def BackStepAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (bs : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs F).Q)
    (z : Part 𝔸 W Fml) (t : 𝔸) (B N : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml Z) : Prop :=
  ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F fz bs gh D σ ((Env.lazyOf M sem E G Rs F).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs F ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs F) D σ q →
    ShownAt M sem E G Rs F q →
    FitsAt sem σ ((Env.lazyOf M sem E G Rs F).part q) z →
    Step M sem σ ((Env.lazyOf M sem E G Rs F).part q) t B N σ₁ →
    Disjoint B (D ∪ supp z.1) →
    SafeActs M σ → σ.out = FMap.empty → σ₁.out = FMap.empty → PrAt bs (lzOf q) →
    BackInvAt M sem E own G Rs F ((D ∪ N ∪ supp z.1, σ₁, q),
      gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom))) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs (gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ N ∪ supp z.1) σ₁ ((Env.lazyOf M sem E G Rs F).part q) (lzOf q) D'' σ'' x'' ∧
      ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x'')

/-- **A move of the rest layer, given**, from `y` to `x₁` with the names made `B`, the names learnt `N`,
the label `l` and the mark `acc`, beside the move of the pool `σ` with that label from the part `g` to
the part `g₁`; `z` is the whole of the pool with `g`.  From a state of the target in the relation with
`(D, σ, g, y)`, the target has one transition to a state in the relation with the state after, at the
part that `x₁` shows: a step, marked only if the state of `E` is in `F`, or a move with the same
mark. -/
def BackRestAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (F : E.Q → Prop) (bs : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g z : Part 𝔸 W Fml)
    (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z)
    (acc : Bool) (σ₁ : Cfg 𝔸 S W Fml Z) (g₁ : Part 𝔸 W Fml)
    (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F fz bs gh D σ g y D' σ' x' →
    BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E F).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty → PrAt bs x₁ →
    g.2 = (LzSt.shown y).2 → g₁.2 = (LzSt.shown x₁).2 → N ⊆ x₁.seen → HeapOk bs g₁ x₁ →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs gh (D ∪ N ∪ supp z.1) σ₁ (LzSt.shown x₁) x₁ D'' σ'' x'' ∧
      (((sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).step (D', σ', x') (D'', σ'', x'') ∧
          (acc = true → F y.env.env)) ∨
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x''))

/-- **A move of the rest layer at which the target stays**: the same hypotheses as `BackRestAt`; the
state of the target is in the relation with the state after.  (A private copy that is put: such a
move is not marked.) -/
def BackStayAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (F : E.Q → Prop) (bs : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g z : Part 𝔸 W Fml)
    (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z)
    (σ₁ : Cfg 𝔸 S W Fml Z) (g₁ : Part 𝔸 W Fml)
    (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F fz bs gh D σ g y D' σ' x' →
    BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E F).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty → PrAt bs x₁ →
    g.2 = (LzSt.shown y).2 → g₁.2 = (LzSt.shown x₁).2 → N ⊆ x₁.seen → HeapOk bs g₁ x₁ →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) →
    LzBackT M sem E F fz bs gh (D ∪ N ∪ supp z.1) σ₁ (LzSt.shown x₁) x₁ D' σ' x'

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
    Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty →
    g.2 = (LzSt.shown y).2 → g₁.2 = (LzSt.shown x₁).2 →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env)

end

end SSA.Ve2a996fe.SC.Pool

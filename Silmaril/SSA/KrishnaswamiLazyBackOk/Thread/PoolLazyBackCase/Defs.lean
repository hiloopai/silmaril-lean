module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackAux.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackCase.lean
   Revision 292a06459da26711d8b4d83684745d756f962404. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V292a0645.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The name of the entry of a node. -/
def Lbl.ent : SSA.Pool.Lbl 𝔸 W Fml → 𝔸
  | .fork a _ => a
  | .stop a _ => a
  | .join a _ => a
  | .detach a => a
  | .newlock ℓ _ _ => ℓ
  | .acquire ℓ _ => ℓ
  | .release ℓ _ => ℓ
  | .destroy ℓ _ => ℓ

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- **What the relation says of the part shown** `g`, at the state `x` of the rest layer: whatever joins
with the state of the model of `g` joins with that of the lazy side, renamed by the bindings to
come. -/
def HeapOk {Q : Type u} [MulAction (FinPerm 𝔸) Q] (bs : List (𝔸 × 𝔸)) (g : Part 𝔸 W Fml)
    (x : LzSt 𝔸 S W Fml Y Q) : Prop :=
  ∀ pre : List (𝔸 × 𝔸), bs = pre ++ x.bound →
    ∀ h z : W, Join h g.1 z → ∃ z', Join h (bdPerm pre • x.prod.1) z'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

/-- **A step of a thread of the pool, given**: what `BackStepOk` asks of it.  From a state of the target
in the relation, the target has a finite run to a state in the relation with the state after the
step. -/
def BackStepAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (bs : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs).Q)
    (z : Part 𝔸 W Fml) (t : 𝔸) (B N : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml Z) : Prop :=
  ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E fz bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs) D σ q →
    ShownAt M sem E G Rs q →
    FitsAt sem σ ((Env.lazyOf M sem E G Rs).part q) z →
    Step M sem σ ((Env.lazyOf M sem E G Rs).part q) t B N σ₁ →
    Disjoint B (D ∪ supp z.1) →
    SafeActs M σ → σ.out = FMap.empty → σ₁.out = FMap.empty → PrAt bs (lzOf q) →
    BackInvAt M sem E own G Rs ((D ∪ N ∪ supp z.1, σ₁, q),
      gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom))) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') ∧
      LzBackT M sem E fz bs (gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))
        (D ∪ N ∪ supp z.1) σ₁ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D'' σ'' x''

/-- **A move of the rest layer, given**, from `y` to `x₁` with the names made `B`, the names learnt `N`,
the label `l` and the mark `acc`, beside the move of the pool `σ` with that label from the part `g` to
the part `g₁`; `z` is the whole of the pool with `g`.  From a state of the target in the relation with
`(D, σ, g, y)`, the target has a finite run to a state in the relation with the state after, at the
part that `x₁` shows; the run has a marked move if the move is marked. -/
def BackRestAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (bs : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g z : Part 𝔸 W Fml)
    (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z)
    (acc : Bool) (σ₁ : Cfg 𝔸 S W Fml Z) (g₁ : Part 𝔸 W Fml)
    (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E fz bs gh D σ g y D' σ' x' →
    BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty → PrAt bs x₁ →
    g.2 = y.shown.2 → g₁.2 = x₁.shown.2 → N ⊆ x₁.seen → HeapOk bs g₁ x₁ →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) (E.part x₁.env.env) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs gh (D ∪ N ∪ supp z.1) σ₁ x₁.shown x₁ D'' σ'' x'' ∧
      (acc = false →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'')) ∧
      (acc = true → ∃ s₁ s₂,
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') s₁ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move s₁ true s₂ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach s₂ (D'', σ'', x''))

/-- **A move of the rest layer, given: the invariants of the source.**  The invariants at
`(D, σ, y)`, with the move of the pool beside it, give the invariants at the state after. -/
def BackInvRestAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g z : Part 𝔸 W Fml)
    (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z)
    (σ₁ : Cfg 𝔸 S W Fml Z) (g₁ : Part 𝔸 W Fml)
    (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty →
    g.2 = y.shown.2 → g₁.2 = x₁.shown.2 →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) (E.part x₁.env.env)

end

end SSA.V292a0645.SC.Pool

module

public import Silmaril.SSA.StageForward.Defs
public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Inv.Defs

/-! Independent extension of Neel Krishnaswami’s ssa-v2 §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-occupied.md`. -/

public section

universe u

namespace SSA.Pool.StageOccupied

open Nom SepAlg
open SSA.Vf590ad4c.SC.Pool (FwdAtW FwdAt FwdMoveTo)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
open SSA.Vcf4d4394.SC.Pool (slotOwn)
variable {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]

@[expose] def stock (σ : Cfg 𝔸 S W Fml X) : Finset (Slot 𝔸) :=
  σ.slots.filter fun i => slotOwn i = false

/-- The heap can accept every part in the table simultaneously. -/
@[expose] def Compatible (σ : Cfg 𝔸 S W Fml X) (h : W) : Prop :=
  ∃ u w, BigJoin (fun i => (σ.part emp i).1) (stock σ) u ∧ Join h u w

/-- Only the addressed entry must be absent from the lazy round. -/
@[expose] def LocalTarget (θ : FinPerm 𝔸) (p : Cfg 𝔸 S W Fml Z) (lb : MvLbl 𝔸 W Fml Zr) : Prop :=
  (∀ k r, lb = .node (.acquire k r) ∨ lb = .node (.release k r) ∨ lb = .node (.destroy k r) →
    p.lk.val (θ k) = none) ∧
  (∀ a r, lb = .node (.join a r) → p.th.val (θ a) = none)

/-- The lower observer may mark, change its heap, allocate and collect;
it does not issue table operations. -/
@[expose] def NoNode (E : Env 𝔸 W Fml Y) : Prop :=
  ∀ s B N lab b t, ¬ E.move s B N (.node lab) b t

/-- Old threads are inactive. Every rest run token belongs to a
private thread, including tokens remaining after detach. -/
@[expose] def Inside (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  x.env.pool.pool = FMap.empty ∧ x.env.free = ∅ ∧ x.pool.tok.dom ⊆ x.priv

@[expose] def Bare (p : Cfg 𝔸 S W Fml Z) : Prop :=
  p.toTbl = Tbl.nil ∧ p.tok = FMap.empty

/-- Read the actual rest also during the intermediate phase of late binding. -/
@[expose] def Inner (v : (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  Inside (E := E) (Sum.elim id Prod.fst v)

@[expose] def Local (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  Bare v.2.1 ∧ Inner (M := M) (sem := sem) (G := G) (Rs := Rs) (F := F) v.2.2

/-- No subtree starts with a fork or lock creation. This uses a closed
set so that infinite trees and partial trees are allowed. -/
@[expose] def NoCreate (t : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∃ U : Set (Tree (thrSigF 𝔸 Fml S).R X), t ∈ U ∧
    ∀ a κ, Tree.node a κ ∈ U →
      a.1 ≠ .inr .fork ∧ a.1 ≠ .inr .newlock ∧ ∀ v, κ v ∈ U

@[expose] def Codes (p : Cfg 𝔸 S W Fml Z) : Prop :=
  ∀ s c r, p.pool.val s = some (c, r) → NoCreate c

@[expose] def Fragment (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  Local v ∧ Codes v.2.1

@[expose] def Paired (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (R : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (τ : A → X) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) : StageForward.Rel S E A X :=
  fun θ pre gh x r l => FwdAt M sem E own G R (fun _ => False) (Sum.map id τ) (Tree.go c)
    θ pre gh x r l ∧ Fragment (M := M) (sem := sem) (E := E) (G := G) (Rs := R) (F := fun _ => False) l

end SSA.Pool.StageOccupied

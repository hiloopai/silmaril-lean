module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSync.Thms

/-! In-step runs of two pools in Neel Krishnaswami's *ssa-v2*, (P2). -/

@[expose] public section

namespace SSA.Pool.PoolTraces

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- A pool and the outer environment. -/
abbrev Whole (S : ActSig.{u}) (E : Env 𝔸 W Fml X) := Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

/-- Two local configurations. Each sees the same table, and sees the
other pool's non-table resources in its environment part. -/
structure PairState (S : ActSig.{u}) (E : Env 𝔸 W Fml X) where
  names : Finset 𝔸
  left : Cfg 𝔸 S W Fml X
  right : Cfg 𝔸 S W Fml X
  leftPart : Part 𝔸 W Fml
  rightPart : Part 𝔸 W Fml
  outer : E.Q

variable {E : Env 𝔸 W Fml X}

/-- Exchange the two readings of a state. -/
def PairState.swap (v : PairState S E) : PairState S E :=
  ⟨v.names, v.right, v.left, v.rightPart, v.leftPart, v.outer⟩

/-- Put a peer in the environment, counting the shared table only once. -/
abbrev bare (σ : Cfg 𝔸 S W Fml X) := σ.withTbl Tbl.nil

/-- The left reading. Apply to `v.swap` for the right reading. -/
def PairState.view (v : PairState S E) :=
  (v.names, v.left, (bare v.right, v.leftPart, v.outer))

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- Both readings describe one whole state, with precisely the same names. -/
structure Aligned (s : Whole S E) (v : PairState S E) : Prop where
  names : s.1 = v.names
  outer : s.2.2 = v.outer
  table : v.left.toTbl = v.right.toTbl
  split : Split s.2.1 v.left (bare v.right)
  leftPart : BigJoin ((bare v.right).part (E.part v.outer)) (bare v.right).slots v.leftPart
  rightPart : BigJoin ((bare v.left).part (E.part v.outer)) (bare v.left).slots v.rightPart
  fits : Fits sem s.2.1 (E.part v.outer)
  ids : s.2.1.pool.dom ∪ s.2.1.out.dom ⊆ v.names

/-- One thread runs, while the other pool sees its matching move.
The identity, fresh and learnt names, and world product are shared. -/
inductive Acting (E : Env 𝔸 W Fml X) : PairState S E → PairState S E → Prop
  | mk {D σ τ σ' g h h' q t B N z l} :
      FitsAt sem σ g z → FitsAt sem τ h z → Step M sem σ g t B N σ' →
      Disjoint B (D ∪ supp z.1) →
      BStep M sem (bare σ) t B N l (bare σ') →
      Move sem τ h l (τ.withTbl σ'.toTbl) h' → Fits sem (τ.withTbl σ'.toTbl) h' →
      BigJoin ((bare σ').part (E.part q)) (bare σ').slots h' →
      Acting E ⟨D, σ, τ, g, h, q⟩ ⟨D ∪ N ∪ supp z.1, σ', τ.withTbl σ'.toTbl, g, h', q⟩

/-- Exactly one external label. A peer may see a quiet move when a result
is taken from the other outbox. -/
def atLabel (E : Env 𝔸 W Fml X) (l : MvLbl 𝔸 W Fml X) : Env 𝔸 W Fml X :=
  ⟨E.Q, E.part, fun q B N a b q' => a = l ∧ E.move q B N a b q'⟩

/-- Reading of one external move by one pool. -/
def Sees (v v' : PairState S E) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml X) (b : Bool) : Prop :=
  ∃ a, BsEnv (S := S) sem (atLabel E l) v.view.2.2 B N a b v'.view.2.2 ∧
    Move sem v.left v.leftPart a v'.left v'.leftPart ∧ Fits sem v'.left v'.leftPart

/-- The two readings of a common external move must agree on the label,
mark, names and successor table. -/
def External (v : PairState S E) (b : Bool) (v' : PairState S E) : Prop :=
  ∃ B N l z, FitsAt sem v.left v.leftPart z ∧ FitsAt sem v.right v.rightPart z ∧
    Disjoint B (v.names ∪ supp z.1) ∧ v'.names = v.names ∪ N ∪ supp z.1 ∧
    v'.left.toTbl = v'.right.toTbl ∧ Sees sem v v' B N l b ∧ Sees sem v.swap v'.swap B N l b

/-- Lockstep product of two local runs. Its transitions do not refer to a whole pool. -/
def paired (E : Env 𝔸 W Fml X) : Sys (PairState S E) where
  step v w := Acting M sem E v w ∨ Acting M sem E v.swap w.swap
  move := External sem
  bot v := v.left.AtBot ∨ v.right.AtBot

/-- A scheduler tick. A finite schedule can be padded with `idle`. -/
inductive Tick
  | idle
  | step
  | move (marked : Bool)

/-- The relation selected at one tick. -/
def Tick.rel {α : Type u} (U : Sys α) : Tick → α → α → Prop
  | .idle => Eq
  | .step => U.step
  | .move b => fun s t => U.move s b t

/-- One actual state sequence, including all the scheduler's choices. -/
def Runs {α : Type u} (U : Sys α) (ticks : ℕ → Tick) (xs : ℕ → α) : Prop :=
  ∀ i, (ticks i).rel U (xs i) (xs (i + 1))

end SSA.Pool.PoolTraces

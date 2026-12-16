module

public import Silmaril.SSA.PoolTraces.Comparison.Finite.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSeq.Thms

/-! Environments that choose a continuation from a relation.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolGuess.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`. See `docs/projects/ssa-pool-comparison.md`. -/

@[expose] public section

universe u

namespace SSA

namespace Sys

variable {St : Type*}

/-- The steps of `U` are steps of `V`, and its moves are moves of `V`, but the moves in `Tk`. -/
structure AgreeM (U V : Sys St) (Tk : St → Bool → St → Prop) : Prop where
  /-- a step is a step -/
  step : ∀ u u', U.step u u' → V.step u u'
  /-- a move is the move, or it is in `Tk` -/
  move : ∀ u b u', U.move u b u' → V.move u b u' ∨ Tk u b u'
  /-- a state at `⊥` is one -/
  bot : ∀ u, U.bot u → V.bot u

section XLe

variable {𝔻 P P' P'' Q : Type*}

/-- What `U` shows from `u`, `V` shows from `v`: an infinite run; a finite run, to the same state of
the environment; and a divergence at one. -/
structure XLe (U : Sys (𝔻 × P × Q)) (V : Sys (𝔻 × P' × Q)) (u : 𝔻 × P × Q) (v : 𝔻 × P' × Q) :
    Prop where
  /-- the infinite runs -/
  infs : U.Inf u → V.Inf v
  /-- the finite runs -/
  covers : ∀ u', U.Reach u u' → ∃ v', V.Reach v v' ∧ v'.2.2 = u'.2.2
  /-- the divergences -/
  divAt : ∀ u', U.Reach u u' → U.Div u' → ∃ v', V.Reach v v' ∧ v'.2.2 = u'.2.2 ∧ V.Div v'

end XLe

end Sys

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' X X' Y Z Z' : Type u}

/-- The tree `v` is the tree `w`, with `μ` at the states of its results on the right. -/
def Img (μ : A → A') (w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (v : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) : Prop :=
  v = Tree.bind w (Tree.rmap μ)

/-- The result `y` is the result `x`, with `μ` at its state if it is on the right. -/
def ImgX (μ : A → A') (x : Y ⊕ A) (y : Y ⊕ A') : Prop := y = Sum.map id μ x

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] {M : Machine 𝔸 S W}

/-- A step of a thread of the pool beside `E`, as a move; or a result `z` of the first pool, which
leaves its outbox: a tree `u` with `Rs z r u`, for the part `r` of the result, is a new thread of the
pool beside `E`, with that part and the run token of the thread. -/
inductive GsThr (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) :
    Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml Z →
      Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop
  | thr {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
      {l₀ : MvLbl 𝔸 W Fml Y} :
      LRel NoRes l l₀ → BsThr M sem E x B N l₀ x' → GsThr M sem E Rs x B N l x'
  | resume {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {z : Z}
      {r : Part 𝔸 W Fml} {o : Option Fml} {u : Tree (thrSigF 𝔸 Fml S).R Y} :
      s ∉ σ₂.pool.dom → s ∉ σ₂.out.dom → Rs z r u →
      BigJoin (((σ₂.setThr s u r).putTok s o).part (E.part q))
        ((σ₂.setThr s u r).putTok s o).slots g₁' →
      GsThr M sem E Rs (σ₂, g₁, q) ∅ ∅ (.cont s z r o) ((σ₂.setThr s u r).putTok s o, g₁', q)

/-- The environment `E` with a pool beside it, which takes the results of the first pool: the
result `z` with the part `r` goes on as a thread `u` of the pool beside `E`, with `Rs z r u`.  The other
moves are those of `E.resume`. -/
def Env.guess (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    Env 𝔸 W Fml Z where
  Q := Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q
  part x := x.2.1
  move x B N l acc x' := (GsThr M sem E Rs x B N l x' ∧ (acc = true → F x.2.2)) ∨
    ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x'

instance Env.guessMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (E.guess M sem Rs F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q))

section Take

variable {E : Env 𝔸 W Fml Y}

/-- **A move that takes a result on the right**, beside a gate, with a tree that the environment
chooses: the result is in the outbox, the gate lets it through, and the tree is a new thread of the
pool beside `E`, with the part of the result and the run token of its thread. -/
def Take (E : Env 𝔸 W Fml Y)
    (Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop)
    (w₁ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool))
    (acc : Bool)
    (w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)) :
    Prop :=
  ∃ (s : 𝔸) (a : A) (r : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y) (g₁' : Part 𝔸 W Fml),
    w₁.2.1.out.val s = some (Sum.inr a, r) ∧ Rs (Sum.inr a) r u ∧
    (w₁.2.2.2 = true ∨ ok w₁.2.2.1) ∧
    s ∉ w₁.2.2.1.1.pool.dom ∧ s ∉ w₁.2.2.1.1.out.dom ∧
    BigJoin (((w₁.2.2.1.1.setThr s u r).putTok s (w₁.2.1.tok.val s)).part (E.part w₁.2.2.1.2.2))
      ((w₁.2.2.1.1.setThr s u r).putTok s (w₁.2.1.tok.val s)).slots g₁' ∧
    w₁.1 ⊆ w₂.1 ∧
    w₂.2 = ((w₁.2.1.dropOut s).dropTok s,
      (((w₁.2.2.1.1.setThr s u r).putTok s (w₁.2.1.tok.val s), g₁', w₁.2.2.1.2.2),
        w₁.2.2.2 || acc))

end Take

end Pool

end SSA

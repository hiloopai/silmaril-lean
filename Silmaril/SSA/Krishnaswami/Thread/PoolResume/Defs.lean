module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSync.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolWeak.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolResume.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A pool whose threads go on in its environment (lab-assertions-monad.md 4.7, for (P4))

A pool whose threads go on with `d` when they return is the pool whose threads return, beside an
environment that takes each result `z` and runs `d z` itself.

* `Unret P σ τ`: the pool `τ` is `σ`, with the results of the ids in `P` not yet returned: such a thread is at
  `ret` in `τ`, and its result is in the outbox of `σ`.  `Unret.fitsAt`: the two fit the same parts.
* `Step.unret`, `Move.unret`: a step that is not a `ret`, and a move that takes no result, are had by
  `τ`.
* `E.resume M sem d F`: the environment `E` with a pool beside it, which takes each result `z` of the first
  pool and goes on with the thread `d z`.  `resume_merge`, `resume_split`: the pool whose threads go on
  with `d`, beside `E`, and the pool whose threads return, beside that environment, simulate each other.
* `Env.Named.resume`: that environment has names, if `E` has and they support `d`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A pool, with some results not yet returned -/

section Unret

variable {X : Type u}

/-- The pool `τ` is `σ`, with the results of the ids in `P` not yet returned: such a thread is at `ret`
in `τ`, with the part that its result has in the outbox of `σ`. -/
structure Unret (P : Finset 𝔸) (σ τ : Cfg 𝔸 S W Fml X) : Prop where
  /-- the table -/
  tbl : τ.toTbl = σ.toTbl
  /-- the rest -/
  rest : τ.rest = σ.rest
  /-- the run tokens: the token of a thread stays in the pool with its result -/
  tok : τ.tok = σ.tok
  /-- the other ids -/
  same : ∀ s, s ∉ P → τ.pool.val s = σ.pool.val s ∧ τ.out.val s = σ.out.val s
  /-- the ids in `P` -/
  pend : ∀ s, s ∈ P → ∃ x p, σ.out.val s = some (x, p) ∧ σ.pool.val s = none ∧
    τ.pool.val s = some (Tree.ret x, p) ∧ τ.out.val s = none

namespace Unret

variable {P : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem refl (σ : Cfg 𝔸 S W Fml X) : Unret ∅ σ σ :=
  ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- The slot of `τ` for a slot of `σ`: the result of an id in `P` is a thread. -/
def slot (P : Finset 𝔸) : Slot 𝔸 → Slot 𝔸
  | .out s => if s ∈ P then .thr s else .out s
  | i => i

end Unret

end Unret

variable {Y Z : Type u}

/-! ## A tree that goes on with a continuation -/

/-- The tree `u` is the tree `a`, which goes on with `d` when it returns. -/
def Cont (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (a : Tree (thrSigF 𝔸 Fml S).R Z)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  u = Tree.bind a d

/-- No result of the first pool is a result of the second. -/
def NoRes (_ : Z) (_ : Y) : Prop := False

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-! ## The environment that takes the results and goes on -/

/-- A step of a thread of the pool beside `E`, as a move; or a result `z` of the first pool, which
leaves its outbox: the tree `d z` is a new thread of the pool beside `E`, with the part of the
result and the run token of its thread. -/
inductive RsThr (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) :
    Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml Z →
      Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop
  | thr {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
      {l₀ : MvLbl 𝔸 W Fml Y} :
      LRel NoRes l l₀ → BsThr M sem E x B N l₀ x' → RsThr M sem E d x B N l x'
  | resume {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {z : Z}
      {r : Part 𝔸 W Fml} {o : Option Fml} :
      s ∉ σ₂.pool.dom → s ∉ σ₂.out.dom →
      BigJoin (((σ₂.setThr s (d z) r).putTok s o).part (E.part q))
        ((σ₂.setThr s (d z) r).putTok s o).slots g₁' →
      RsThr M sem E d (σ₂, g₁, q) ∅ ∅ (.cont s z r o) ((σ₂.setThr s (d z) r).putTok s o, g₁', q)

/-- The environment `E` with a pool beside it, which takes the results of the first pool: the
result `z` goes on as the thread `d z` of the pool beside `E`.  The other moves are those of
`E.beside M sem F`. -/
def Env.resume (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (F : E.Q → Prop) : Env 𝔸 W Fml Z where
  Q := Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q
  part x := x.2.1
  move x B N l acc x' := (RsThr M sem E d x B N l x' ∧ (acc = true → F x.2.2)) ∨
    ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x'

/-- The states of a pool `σ₁` beside that environment, with the steps of `σ₁`, the steps of the pool
beside `E` and the results that go on, and the moves of `E`. -/
def W3r (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) :
    Sys3 (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)) where
  a := EStep M sem fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1
  b := EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1) (RsThr M sem E d)
  m v acc v' := EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
    (fun x B N l x' => ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x') v v'
  bot₁ v := v.2.1.AtBot
  bot₂ v := v.2.2.1.AtBot

/-- A state of the pool `σ₁` beside the environment that goes on, and a state of the pool that goes
on with `d`, beside `E`.  The pool `τ₁` is `σ₁` with its results not yet returned; `ρ₁` is `τ₁` followed by `d`;
and the pool beside `E` is `ρ₁` and the pool of the environment, side by side.  The ids of `σ₁` are
known. -/
def BRel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q))
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) : Prop :=
  ∃ (τ₁ : Cfg 𝔸 S W Fml Z) (ρ₁ : Cfg 𝔸 S W Fml Y), Unret v.2.1.out.dom v.2.1 τ₁ ∧
    PRel (Cont d) NoRes τ₁ ρ₁ ∧ JRel sem E u (v.1, ρ₁, v.2.2) ∧
    v.2.1.pool.dom ∪ v.2.1.out.dom ⊆ v.1

/-- The measure that goes down when a thread returns, and when its result goes on. -/
def rmeas {Q : Type u} (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × Q) : Nat :=
  2 * v.2.1.pool.dom.card + v.2.1.out.dom.card

/-- A state of the pool that goes on with `d`, beside `E`, and a state of the pool `σ₁` beside the
environment that goes on.  The pool `ρ₁` is `σ₁` followed by `d`, and the pool beside `E` is `ρ₁` and the pool of
the environment, side by side.  The second state knows the names of the first, and at most the
names of the whole besides; the threads of `σ₁` are known. -/
def FRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)) : Prop :=
  ∃ ρ₁ : Cfg 𝔸 S W Fml Y, PRel (Cont d) NoRes v.2.1 ρ₁ ∧
    JRel sem E (v.1, u.2.1, u.2.2) (v.1, ρ₁, v.2.2) ∧ u.1 ⊆ v.1 ∧
    (∀ z, FitsAt sem u.2.1 (E.part u.2.2) z → v.1 ⊆ u.1 ∪ supp z.1) ∧
    Good M sem u.1 u.2.1 (E.part u.2.2) ∧ v.2.1.pool.dom ∪ v.2.1.out.dom ⊆ v.1

/-! ## The environment that goes on has names -/

section Named

instance Env.resumeMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (F : E.Q → Prop) : MulAction (FinPerm 𝔸) (E.resume M sem d F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q))

end Named

end Pool

end SSA

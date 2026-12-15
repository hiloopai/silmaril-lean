module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The scheduler and the pool with its parts (lab-assertions-monad.md 4.8, Proposition 4)

A state of the scheduler has the trees of the threads, with no formula, and a table that says
which locks are held and which children are joinable.  A pool with its parts has the trees with
their formulas, a part for each thread, and a table with formulas and parts.  Here the two are
related, for a closed program: a pool beside a part `g` of the environment that does not move.

* `tid t₀ i`: the id in the pool of the thread `i` of the scheduler.  The main thread has the id `t₀`.
* `Corr t₀ D σs σ`: the state `σs` of the scheduler and the pool `σ` have the same threads, with the same
  trees, and the same table.  A thread of `σs` that has ended is in the pool, or it has left it.
* `mainPost t₀`: any result for the main thread, and none for a child.
* `Rel M sem t₀ g D σs w σ`: `Corr`; the state `w` of the model is the product of all the parts and `g`; each
  thread of the pool is safe with its part, and a child does not return.
* `GStep M sem g D σ B D' σ'`: a step of the pool beside `g`, with the names known before and after, and
  the names made.  `RunG`: a run of such steps.  `DivG`: the pool goes on for ever, or has a thread
  at `⊥`.  `DivG.of_runs`, `DivG.step`, `DivG.of_run`.
* `Corr.setThr`, `Corr.addThr`, `Corr.dropThr`, `Corr.detach`, `Corr.setLock`, `Corr.dropLock`: what a step of a
  thread, and what a change of the table, does to `Corr`.  `Corr.leave`, `Corr.ret`: a thread leaves the pool,
  and the scheduler does not move.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸]

/-- The id in the pool of a thread of the scheduler: its own for a child, and `t₀` for the main
thread. -/
def tid (t₀ : 𝔸) : Thr 𝔸 → 𝔸
  | .inl a => a
  | .inr _ => t₀

/-- The state of a lock of the table, for the scheduler. -/
def LockE.st {P : Type u} : LockE P → LockSt
  | .free _ => LockSt.free
  | .held => LockSt.held

variable [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X]

/-- The state `σs` of the scheduler and the pool `σ` have the same threads, trees and table.  `D` is
the names known. -/
structure Corr (t₀ : 𝔸) (D : Finset 𝔸) (σs : St 𝔸 S X) (σ : Cfg 𝔸 S W Fml X) : Prop where
  /-- the id of the main thread is known -/
  main : t₀ ∈ D
  /-- it is not the id of a child -/
  fresh : t₀ ∉ σs.thr.dom
  /-- the ids of the children are known -/
  thrD : σs.thr.dom ⊆ D
  /-- the locks are known -/
  lkD : σs.lk.dom ⊆ D
  /-- the names known support the trees of the scheduler -/
  sup : ∀ i tr, σs.tree i = some tr → Supports (↑D : Set 𝔸) tr
  /-- a thread of the scheduler is in the pool with its tree; or it has left the pool: it is at
  `stop`, or it is at `ret x` and the outbox has `x` -/
  tree : ∀ i tr, σs.tree i = some tr →
    (∃ c p, σ.pool.val (tid t₀ i) = some (c, p) ∧ tr = Tree.forget c) ∨
    (tid t₀ i ∉ σ.pool.dom ∧
      ((tid t₀ i ∉ σ.out.dom ∧ ∃ κ, tr = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) ∨
        ∃ x p, σ.out.val (tid t₀ i) = some (x, p) ∧ tr = Tree.ret x))
  /-- a thread of the pool is a thread of the scheduler -/
  pool : ∀ a ∈ σ.pool.dom, ∃ i ∈ σs.threads, tid t₀ i = a
  /-- only the main thread has a result in the outbox -/
  out : ∀ a ∈ σ.out.dom, a = t₀
  /-- the threads of the table are the joinable children -/
  th : ∀ a, σs.mode a = some ThrMode.joinable ↔ a ∈ σ.th.dom
  /-- a thread of the table is running exactly if it is in the pool -/
  run : ∀ a Q e, σ.th.val a = some (Q, e) → (e = ThrE.running ↔ a ∈ σ.pool.dom)
  /-- the locks are the same, and held in one exactly if held in the other -/
  lk : ∀ ℓ, σs.lk.val ℓ = (σ.lk.val ℓ).map fun e => e.2.st

/-- The postcondition at `ret`: any result for the main thread, and none for a child. -/
def mainPost (t₀ : 𝔸) : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml) := fun t _ => {_y | t = t₀}

/-- The configuration `(σs, w)` of the scheduler and the pool `σ` beside `g` are related, knowing `D`. -/
structure Rel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (t₀ : 𝔸)
    (g : Part 𝔸 W Fml) (D : Finset 𝔸) (σs : St 𝔸 S X) (w : W) (σ : Cfg 𝔸 S W Fml X) : Prop where
  /-- the same threads, trees and table -/
  corr : Corr t₀ D σs σ
  /-- the state of the model is the product of all the parts and `g` -/
  whole : ∃ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ)
  /-- each thread is safe with its part, and a child does not return -/
  safe : ∀ t c p, σ.pool.val t = some (c, p) →
    M.SafeD sem (mainPost t₀ t) (σ.stopPost sem t) D c p
  /-- the ids of the run tokens of the whole are known: a new thread gets an id that has no run
  token -/
  runs : ∀ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ) → τ.2.2.dom ⊆ D

/-- A step of the pool beside the part `g` of the environment, which does not move.  The pool
fits.  The names `B` that the step makes avoid the names known and the names of the state; after
it the names of the state before are known, and the names that the thread has learnt. -/
inductive GStep (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (g : Part 𝔸 W Fml) :
    Finset 𝔸 → Cfg 𝔸 S W Fml X → Finset 𝔸 → Finset 𝔸 → Cfg 𝔸 S W Fml X → Prop
  | mk {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} :
      FitsAt sem σ g z → Step M sem σ g t B N σ' → Disjoint B (D ∪ supp z.1) →
      GStep M sem g D σ B (D ∪ N ∪ supp z.1) σ'

/-- A run of the pool beside `g`, with the names that its steps make. -/
inductive RunG (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (g : Part 𝔸 W Fml) :
    Finset 𝔸 → Cfg 𝔸 S W Fml X → Finset 𝔸 → Finset 𝔸 → Cfg 𝔸 S W Fml X → Prop
  | refl (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : RunG M sem g D σ ∅ D σ
  | step {D D₁ D' : Finset 𝔸} {σ σ₁ σ' : Cfg 𝔸 S W Fml X} {B B' : Finset 𝔸} :
      GStep M sem g D σ B D₁ σ₁ → RunG M sem g D₁ σ₁ B' D' σ' → RunG M sem g D σ (B ∪ B') D' σ'

/-- The pool beside `g` goes on for ever, or comes by steps to a pool with a thread at `⊥`. -/
def DivG (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (g : Part 𝔸 W Fml)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∃ I : Finset 𝔸 → Cfg 𝔸 S W Fml X → Prop, I D σ ∧ ∀ D σ, I D σ →
    (∃ t p, σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)) ∨
      ∃ B D' σ', GStep M sem g D σ B D' σ' ∧ I D' σ'

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-! ## Runs -/

namespace RunG

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- One step. -/
theorem single {B : Finset 𝔸} (h : GStep M sem g D σ B D' σ') : RunG M sem g D σ B D' σ' := by
  have := RunG.step h (RunG.refl D' σ')
  rwa [Finset.union_empty] at this

end RunG

end Pool

end SSA

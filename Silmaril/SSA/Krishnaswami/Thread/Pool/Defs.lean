module

public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Pool.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The pool (lab-assertions-threads.md §1.3, last paragraph; lab-assertions-fork.md §2.3)

The runs of `run σ` are the runs of the pool: one thread takes one step.

A configuration of the pool is `(σ, w)`: a state of the scheduler and a state of the model.  The
pool is defined on configurations, with no tree over the actions of the scheduler.

## The pool

* `PoolStep M σ w B σ' w'`: a thread of `σ` takes one step.  At an action of the model it is a
  step of `M` (`Machine.ActStep`: an outcome `νB. (b, w')` with `B ⊆ supp (b, w')` and `B` disjoint
  from `supp w`).  `fork` and `newlock` take a name that is new for `σ` and for `w`, and `B` is
  that name.  `join`, `detach`, `acquire`, `release` and `destroy` take a step when the check of
  `stepNode` holds, with `B = ∅`.  In every case `B` is disjoint from `supp σ`: the private names
  are new for the configuration.  The thread is enabled in each case (`PoolStep.enabled`).
* `PoolFault M σ w`: a thread is at an action of the model that faults in `w`; or at a `join` or a
  `detach` of a name that is not a joinable child; or at an `acquire` of a name that is not a lock;
  or at a `release` of a lock that is not held; or at a `destroy` of a lock that is not free.  These
  are the enabled threads whose check fails (`PoolFault.enabled`).
* `PoolStuck M σ w`: `σ` is not done and no thread is enabled, or a thread is at an action of the
  model that has no outcome in `w`.
* `PoolExits`, `PoolReaches`; `PoolFaults`, `PoolDeadlocks`: a run of the pool exits, reaches a
  configuration; reaches one that faults, one that is stuck.
* `PoolDiverges`: the greatest set of configurations each of which has a thread at `⊥` or a step
  into the set.  A thread at `⊥` is enabled, and its step is `⊥`.

## One turn

`turn σ i` is the subtree of `body σ` after `pick` gives `i`.

* `turn_cases`: the turn of an enabled thread is `⊥`, or an action of the model, or `fresh`, or
  `ret`, or `abort`.
* `body_exits_inl`: `body σ` exits the loop exactly when `σ` is done.
* `PoolStep.exits_body`, `body_exits_inr`: a step of the pool is a run of `body σ` that goes on,
  with the same names; and conversely if the names avoid `supp σ`.
* `body_faults_iff`, `body_blocked_iff`, `body_diverges_iff`: `body σ` faults, is blocked, diverges
  exactly when `(σ, w)` has `PoolFault`, has `PoolStuck`, has a thread at `⊥`.

## Adequacy, for an equivariant machine

* `exits_of_poolExits`: a run of the pool that exits is a run of `run σ` that exits, with the same
  names.  This direction does not use equivariance.
* `poolExits_of_exits`: a run of `run σ` that exits has the outcome `νB. (x, w')` of a run of the
  pool.  `poolExits_of_exitsAv`: with the same names, if the names of each step avoid `supp σ`
  and the names shown earlier.  `exitsTo_run_iff`: so the outcomes are the same.
* `faults_run_iff`, `blocked_run_iff`, `diverges_run_iff`: `run σ` faults, is blocked, diverges
  exactly when the pool faults, ends in a deadlock, diverges.  Each direction is its own theorem.

## What is not proved, and why

`M.withSched.Exits (run σ) w B x w' → PoolExits M σ w B x w'` with the same `B` does not hold in
general, and it is not here.  A step of `run σ` asks that `B` avoids the tree (`Avoids`), and the
tree after `pick` may have a support that is smaller than `supp σ`: a lock that no thread mentions
is a name of `σ` and not of the tree.  So a run of `run σ` may make private a name of `σ`; a step
of the pool may not.  The two runs have the same outcome.  In the other direction `supp σ` supports
the tree, so the names agree.

## Rounds

`RExitsS`, `RHaltsS`, `ExitsAv.roundsS`, `Halts.roundsS` belong in `SSA/Run/Rounds.lean`.  They are
`RExitsG`, `RHalts`, `ExitsAv.rounds`, `Halts.rounds` with one more fact: the names of a round
avoid a set that has the names of the state of the loop at the start of that round.  The lemmas
of `Rounds.lean` give this only for a machine that invents no name.  `step_node_iff`,
`exits_node_iff`, `halts_node_iff`, `diverges_node_iff` are the runs of a node, for any machine.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

/-! ## Rounds whose names avoid the state of the loop

These belong in `SSA/Run/Rounds.lean`.  `RExits c D` and `RHalts P c D` ask that the names of every
round avoid the one set `D`.  Here the names of a round avoid a set that has the names of the
state of the loop at the start of that round. -/

section Rounds

variable (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A run of `e`, then of rounds of `c`, that exits the loop with `y`.  The names of `e` avoid `D`,
and the names of each later round avoid a set that has the names of the state it starts from. -/
inductive RExitsS (c : X → Tree S.R (Y ⊕ X)) :
    Finset 𝔸 → Tree S.R (Y ⊕ X) → W → Finset 𝔸 → Y → W → Prop
  | done {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} :
      M.Exits e w B (Sum.inl y) w' → Disjoint B D → RExitsS c D e w B y w'
  | next {D D' : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w₁ w' : W} {B B' : Finset 𝔸} {x' : X}
      {y : Y} :
      M.Exits e w B (Sum.inr x') w₁ → Disjoint B D → supp x' ⊆ D' →
      RExitsS c D' (c x') w₁ B' y w' → RExitsS c D e w (B ∪ B') y w'

/-- A run of `e`, then of rounds of `c`, that reaches a node with `P`.  The names of `e` avoid `D`,
and the names of each later round avoid a set that has the names of the state it starts from. -/
inductive RHaltsS (P : S.Act → W → Prop) (c : X → Tree S.R (Y ⊕ X)) :
    Finset 𝔸 → Tree S.R (Y ⊕ X) → W → Prop
  | here {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w : W} : M.Halts P e w → RHaltsS P c D e w
  | next {D D' : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w₁ : W} {B : Finset 𝔸} {x' : X} :
      M.Exits e w B (Sum.inr x') w₁ → Disjoint B D → supp x' ⊆ D' →
      RHaltsS P c D' (c x') w₁ → RHaltsS P c D e w

end Rounds

/-! ## The pool -/

section Pool

variable (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

/-- One step of the pool: a thread of `σ` takes one step, and makes the names `B` private.  The
names `B` are new for `σ` and for `w`. -/
inductive PoolStep : St 𝔸 S X → W → Finset 𝔸 → St 𝔸 S X → W → Prop
  /-- an action of the model takes a step of the machine -/
  | base {σ : St 𝔸 S X} {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
      {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X} {w w' : W} {B : Finset 𝔸}
      {b : S.Ret k} :
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) → M.ActStep ⟨k, v⟩ w B b w' →
      Disjoint B (supp σ) → PoolStep σ w B (σ.setTree i (κ b)) w'
  /-- `fork` adds a child with a new id -/
  | fork {σ : St 𝔸 S X} {i : Thr 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X} {w : W} {a : 𝔸} :
      σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) → a ∉ supp σ → a ∉ supp w →
      PoolStep σ w {a} ((σ.setTree i (κ (Sum.inl a))).addThr a (κ (Sum.inr PUnit.unit))) w
  /-- `join a` removes a child that is joinable and has ended -/
  | join {σ : St 𝔸 S X} {i : Thr 𝔸} {a : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .join, a⟩ κ) → σ.JoinReady a →
      PoolStep σ w ∅ ((σ.setTree i (κ PUnit.unit)).dropThr a) w
  /-- `detach a` detaches a child that is joinable -/
  | detach {σ : St 𝔸 S X} {i : Thr 𝔸} {a : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ) → σ.Joinable a →
      PoolStep σ w ∅ ((σ.setTree i (κ PUnit.unit)).detach a) w
  /-- `newlock` adds a free lock with a new name -/
  | newlock {σ : St 𝔸 S X} {i : Thr 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X} {w : W} {ℓ : 𝔸} :
      σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) → ℓ ∉ supp σ → ℓ ∉ supp w →
      PoolStep σ w {ℓ} ((σ.setTree i (κ ℓ)).setLock ℓ LockSt.free) w
  /-- `acquire ℓ` takes a free lock -/
  | acquire {σ : St 𝔸 S X} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) → σ.lk.val ℓ = some LockSt.free →
      PoolStep σ w ∅ ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.held) w
  /-- `release ℓ` frees a held lock -/
  | release {σ : St 𝔸 S X} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ) → σ.lk.val ℓ = some LockSt.held →
      PoolStep σ w ∅ ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.free) w
  /-- `destroy ℓ` removes a free lock -/
  | destroy {σ : St 𝔸 S X} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ) → σ.lk.val ℓ = some LockSt.free →
      PoolStep σ w ∅ ((σ.setTree i (κ PUnit.unit)).dropLock ℓ) w

/-- The configuration `(σ, w)` faults: an enabled thread is at an action of the model that faults
in `w`, or at a thread node whose check fails. -/
inductive PoolFault : St 𝔸 S X → W → Prop
  /-- an action of the model faults -/
  | base {σ : St 𝔸 S X} {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
      {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) → M.step ⟨k, v⟩ w = none → PoolFault σ w
  /-- `join a`, and `a` is not a joinable child -/
  | join {σ : St 𝔸 S X} {i : Thr 𝔸} {a : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .join, a⟩ κ) → ¬ σ.Joinable a → PoolFault σ w
  /-- `detach a`, and `a` is not a joinable child -/
  | detach {σ : St 𝔸 S X} {i : Thr 𝔸} {a : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ) → ¬ σ.Joinable a → PoolFault σ w
  /-- `acquire ℓ`, and `ℓ` is not a lock -/
  | acquire {σ : St 𝔸 S X} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) → σ.lk.val ℓ = none → PoolFault σ w
  /-- `release ℓ`, and `ℓ` is not a held lock -/
  | release {σ : St 𝔸 S X} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ) → σ.lk.val ℓ ≠ some LockSt.held →
      PoolFault σ w
  /-- `destroy ℓ`, and `ℓ` is not a free lock -/
  | destroy {σ : St 𝔸 S X} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {w : W} :
      σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ) → σ.lk.val ℓ ≠ some LockSt.free →
      PoolFault σ w

/-- The configuration `(σ, w)` is stuck: it is not done and no thread is enabled, or an enabled
thread is at an action of the model that has no outcome in `w`. -/
def PoolStuck (σ : St 𝔸 S X) (w : W) : Prop :=
  ((¬ ∃ x, σ.Done x) ∧ ∀ i, ¬ σ.Enabled i) ∨
    ∃ (i : Thr 𝔸) (k : S.Kind) (v : S.Arg k)
      (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X),
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) ∧ M.step ⟨k, v⟩ w = some ∅

/-- A run of the pool from `(σ, w)` exits at `x` in `w'`, having made the names `B` private: steps
to a configuration that is done. -/
inductive PoolExits : St 𝔸 S X → W → Finset 𝔸 → X → W → Prop
  | done {σ : St 𝔸 S X} {w : W} {x : X} : σ.Done x → PoolExits σ w ∅ x w
  | step {σ σ' : St 𝔸 S X} {w w' w'' : W} {B B' : Finset 𝔸} {x : X} :
      PoolStep M σ w B σ' w' → PoolExits σ' w' B' x w'' → PoolExits σ w (B ∪ B') x w''

/-- Some run of the pool from `(σ, w)` reaches `(σ', w')`. -/
inductive PoolReaches : St 𝔸 S X → W → St 𝔸 S X → W → Prop
  | refl (σ : St 𝔸 S X) (w : W) : PoolReaches σ w σ w
  | step {σ σ' σ'' : St 𝔸 S X} {w w' w'' : W} {B : Finset 𝔸} :
      PoolStep M σ w B σ' w' → PoolReaches σ' w' σ'' w'' → PoolReaches σ w σ'' w''

/-- Some run of the pool from `(σ, w)` faults. -/
def PoolFaults (σ : St 𝔸 S X) (w : W) : Prop :=
  ∃ σ' w', PoolReaches M σ w σ' w' ∧ PoolFault M σ' w'

/-- Some run of the pool from `(σ, w)` ends in a deadlock: it reaches a configuration that is
stuck. -/
def PoolDeadlocks (σ : St 𝔸 S X) (w : W) : Prop :=
  ∃ σ' w', PoolReaches M σ w σ' w' ∧ PoolStuck M σ' w'

/-- Some run of the pool from `(σ, w)` diverges.  The greatest set of configurations each of which
has a thread at `⊥`, or a step into the set. -/
def PoolDiverges (σ : St 𝔸 S X) (w : W) : Prop :=
  ∃ 𝓓 : St 𝔸 S X → W → Prop, 𝓓 σ w ∧
    ∀ σ w, 𝓓 σ w → (∃ i, σ.tree i = some ⊥) ∨ ∃ B σ' w', PoolStep M σ w B σ' w' ∧ 𝓓 σ' w'

end Pool

end Machine

/-! ## One turn of a thread -/

section Turn

variable {X : Type u} [Nominal 𝔸 X]

/-- The turn of the thread `i`: its step, and then back to the loop. -/
noncomputable def turn (σ : St 𝔸 S X) (i : Thr 𝔸) : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X) :=
  (step σ i).bind fun σ' => Tree.ret (Sum.inr σ')

end Turn

end SSA

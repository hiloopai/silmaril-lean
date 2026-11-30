module

/-!
The closed, no-fork pool fragment of the PLDI 2025 Tree Borrows
[artifact](https://zenodo.org/records/15002703), `coq_artifact.zip` SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.

See `simulation/language.v` for the pool semantics and
`simulation/closed_sim.v:csim_expr_inner` for the step and value clauses.
A step replaces one thread at its existing index and can change shared state.
In the local obligation the program tables are parameters of the two leaf step
relations and the selected thread is the entire expression (empty context).
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

abbrev Thread (Expr Value : Type) := Expr ⊕ Value

/-- A closed primitive step with an empty fork list. Only non-values can step. -/
abbrev Step (Expr Value State : Type) := State → Expr → Thread Expr Value → State → Prop

structure Pool (Expr Value State : Type) where
  threads : List (Thread Expr Value)
  state : State

variable {Expr Value State : Type}

/-- Replace a selected slot and set the shared state. Runs supply an in-bounds lookup. -/
@[expose] def Pool.replace (pool : Pool Expr Value State) (i : Nat)
    (thread : Thread Expr Value) (state : State) : Pool Expr Value State :=
  ⟨pool.threads.set i thread, state⟩

/-- A run of a single thread in shared state with no intervening peer steps. -/
inductive LocalSteps (step : Step Expr Value State) :
    Nat → Thread Expr Value → State → Thread Expr Value → State → Prop
  | refl {e : Thread Expr Value} {s : State} : LocalSteps step 0 e s e s
  | cons {e : Expr} {next last : Thread Expr Value} {s s' s'' : State} {n : Nat} :
      step s e next s' → LocalSteps step n next s' last s'' →
      LocalSteps step (n + 1) (.inl e) s last s''

inductive PoolStep (step : Step Expr Value State) :
    Pool Expr Value State → Nat → Pool Expr Value State → Prop
  | run {pool : Pool Expr Value State} {i : Nat} {e : Expr}
      {next : Thread Expr Value} {state : State} :
      pool.threads[i]? = some (.inl e) → step pool.state e next state →
      PoolStep step pool i (pool.replace i next state)

inductive PoolSteps (step : Step Expr Value State) :
    Pool Expr Value State → List Nat → Pool Expr Value State → Prop
  | refl {pool : Pool Expr Value State} : PoolSteps step pool [] pool
  | cons {pool next last : Pool Expr Value State} {i : Nat} {schedule : List Nat} :
      PoolStep step pool i next → PoolSteps step next schedule last →
      PoolSteps step pool (i :: schedule) last

@[expose] def Reducible (step : Step Expr Value State) (state : State) (e : Expr) : Prop :=
  ∃ next state', step state e next state'

/-- Every running thread is reducible in every finitely reachable pool. -/
@[expose] def PoolSafe (step : Step Expr Value State) (pool : Pool Expr Value State) : Prop :=
  ∀ {schedule : List Nat} {last : Pool Expr Value State}, PoolSteps step pool schedule last →
    ∀ {i : Nat} {e : Expr}, last.threads[i]? = some (.inl e) → Reducible step last.state e

/-- As in the artifact, a single reachable stuck thread suffices for source UB. -/
@[expose] def ReachableUB (step : Step Expr Value State) (pool : Pool Expr Value State) : Prop :=
  ∃ (schedule : List Nat) (last : Pool Expr Value State), PoolSteps step pool schedule last ∧
    ∃ (i : Nat) (e : Expr), last.threads[i]? = some (.inl e) ∧ ¬ Reducible step last.state e

/-- Pure obligations for the closed clauses of `csim_expr_inner`.
`stateRel` relates target state to source state and its pool.
`threadRel` is evidence indexed by thread id and stable under other slots'
state updates. The selected slot produces new evidence and reestablishes
`stateRel` after each match. A natural-number rank on the selected pair
bounds consecutive target-only steps of that pair. Positive source progress
can reset the rank. `finish` permits a finite source-only suffix. -/
structure LocalSimulation (targetStep sourceStep : Step Expr Value State)
    (observe : Value → Value → Prop) where
  stateRel : State → State → List (Thread Expr Value) → Prop
  threadRel : Nat → Thread Expr Value → Thread Expr Value → Prop
  rank : Nat → Thread Expr Value → Thread Expr Value → Nat
  progress : ∀ {state : State} {source : Pool Expr Value State} {i e peer},
    stateRel state source.state source.threads →
    source.threads[i]? = some peer → PoolSafe sourceStep source →
    threadRel i (.inl e) peer → Reducible targetStep state e
  matchStep : ∀ {state nextState : State} {source : Pool Expr Value State} {i e peer next},
    stateRel state source.state source.threads →
    source.threads[i]? = some peer → PoolSafe sourceStep source →
    threadRel i (.inl e) peer → targetStep state e next nextState →
    ∃ n peer' state',
      LocalSteps sourceStep n peer source.state peer' state' ∧
      stateRel nextState state' (source.threads.set i peer') ∧
      threadRel i next peer' ∧
      (n = 0 → rank i next peer' < rank i (.inl e) peer)
  finish : ∀ {state : State} {source : Pool Expr Value State} {i value peer},
    stateRel state source.state source.threads →
    source.threads[i]? = some peer → PoolSafe sourceStep source →
    threadRel i (.inr value) peer →
    ∃ n value' state', LocalSteps sourceStep n peer source.state (.inr value') state' ∧
      observe value value'

/-- The same thread ids are present on both sides, and each pair has local evidence. -/
@[expose] def LocalSimulation.Related {targetStep sourceStep : Step Expr Value State}
    {observe : Value → Value → Prop} (sim : LocalSimulation targetStep sourceStep observe)
    (target source : Pool Expr Value State) : Prop :=
  sim.stateRel target.state source.state source.threads ∧
    target.threads.length = source.threads.length ∧
    ∀ i t s, target.threads[i]? = some t → source.threads[i]? = some s → sim.threadRel i t s

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

module

public import Init

/-!
# Stacked Borrows for one location

Ralf Jung, Hoang-Hai Dang, Jeehoon Kang, and Derek Dreyer, *Stacked Borrows: An Aliasing
Model for Rust*, POPL 2020, <https://doi.org/10.1145/3371109>.
The authors' [paper PDF](https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf) has
SHA-256 `a342838a2c5c566e0374cad1f583837ed9c8abb68b62ec5ecc076c469c5d3439`.

## Semantics and rule correspondence

This module models a single already-allocated location with an ordered stack of unprotected
`Unique` tags (`State.stack`, stored top-first, reversing the paper's bottom-first `S ++ [ι]`
convention):

- `State.initial` constructs the singleton root stack `[0]` (§3.2) with `nextTag = 1` and an
  initial `Int` payload.
- `writeStack` implements `FindGranting` followed by `FindFirstWIncompat` and stack truncation
  for `Access(AccessWrite, S, t, C)` with a `Unique` granting item (§6.2, Fig. 3): it locates
  the topmost matching tag and discards all items above it.
- `step` on `.write tag value` corresponds to `OS-access` (§6.1, Fig. 2) for `AccessWrite`
  covering the whole location, updating `State.value` and returning `Observation.wrote`.
- `step` on `.retag parent` corresponds to `OS-retag` (§6.1, Fig. 2) and `Reborrow`/`GrantTag`
  (§6.3, Fig. 4) for `RetagKind = Default`, `PtrKind = Ref(Mutable)`, `prot = none`: it
  performs the `AccessWrite` stack effect for `parent`, pushes `state.nextTag` on top,
  increments `nextTag`, and returns `Observation.retagged`.

## Assumptions, caveats, and differences from the paper and Miri

- **Payload and faults:** §6.1 delegates memory values to the surrounding operational semantics
  and models illegal accesses as `⊥` (a stuck transition / UB). Here `State` carries an
  initialized `Int` cell directly, a missing granting item produces an explicit
  `Fault.noGrantingItem`, and `run` stops at the first fault while retaining earlier
  observations.
- **Invariant responsibility:** `State` is a plain record and does not enforce tag uniqueness
  or `tag < nextTag` in its type; callers start from `State.initial` and advance via `step` or
  `run`. `AdmittedTrace` is a syntactic scope check on planned tag numbers (reserving one fresh
  tag per `.retag`), independent of whether an earlier step faults or pops a tag.
- **Outside this fragment (vs. paper and Miri):** reads (which disable `Unique` items in
  Fig. 3), `SharedRO`/`SharedRW`/`Disabled` permissions, `UnsafeCell` / `FrozenIter`,
  protectors and `CallId` (`FnEntry`), raw and untagged pointers (`Raw`), `Box`, two-phase
  borrows, multi-location memory, and allocation/deallocation events (`EAlloc`/`EDealloc`).

## Proofs vs. tests and running examples

General step characterizations live in `Silmaril.Semantics.Rust.StackedBorrows.Thms` (proved in
`Silmaril.Proofs.Semantics.Rust.StackedBorrows.Write`). Concrete kernel-checked trace examples
live in `Silmaril.Semantics.Rust.StackedBorrows.Tests` and can be run with:

```sh
lake build --wfail +Silmaril.Semantics.Rust.StackedBorrows.Tests
```

## Current scope

This is a standalone model-local semantics; wiring into shared IRs and typed-import interfaces
is follow-up work.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows

/-- The numeric identifier of a tagged pointer to the sole location. -/
abbrev Tag := Nat

/-- State of the single allocated integer location and its borrow stack. -/
structure State where
  value : Int
  /-- The live unique tags, top first. -/
  stack : List Tag
  /-- The first unissued tag. Keep it even when writes remove tags. -/
  nextTag : Tag
  deriving DecidableEq, Repr

/-- The already allocated location with its initial value and root tag `0`. -/
def State.initial (value : Int) : State := ⟨value, [0], 1⟩

/-- Admitted single-location operations: default mutable-reference retag and whole-cell write. -/
inductive Action where
  | retag (parent : Tag)
  | write (tag : Tag) (value : Int)
  deriving DecidableEq, Repr

/-- The preexisting tag used by the action. -/
def Action.tag : Action → Tag
  | .retag parent => parent
  | .write tag _ => tag

/-- An action can refer to any issued tag. Whether it still grants access is a step check. -/
def Action.admitted (action : Action) (nextTag : Tag) : Bool :=
  decide (action.tag < nextTag)

/-- Observable result of a successful step. -/
inductive Observation where
  | retagged (tag : Tag)
  | wrote
  deriving DecidableEq, Repr

/-- Explicit fault corresponding to a failed `FindGranting` premise in Fig. 3. -/
inductive Fault where
  | noGrantingItem (tag : Tag)
  deriving DecidableEq, Repr

/-- Find the granting item, keeping it and all items below it. -/
def writeStack (tag : Tag) : List Tag → Option (List Tag)
  | [] => none
  | head :: tail => if head = tag then some (head :: tail) else writeStack tag tail

/-- Execute an action on a state reached from `State.initial`. A retag has the stack
effect of a write but keeps the cell value. An error returns no updated state. -/
def step (state : State) (action : Action) : Except Fault (Observation × State) :=
  match writeStack action.tag state.stack with
  | none => .error (.noGrantingItem action.tag)
  | some stack =>
    match action with
    | .retag _ =>
      .ok (.retagged state.nextTag, { state with
        stack := state.nextTag :: stack
        nextTag := state.nextTag + 1 })
    | .write _ value => .ok (.wrote, { state with stack := stack, value := value })

/-- Check tag references relative to a starting fresh counter. Each planned retag reserves
the next tag for references later in the trace. Execution reaches those references only if
the retag succeeds. The check permits faults on previously issued tags. -/
def admittedFrom (nextTag : Tag) : List Action → Bool
  | [] => true
  | action :: rest =>
    action.admitted nextTag &&
      match action with
      | .retag _ => admittedFrom (nextTag + 1) rest
      | .write _ _ => admittedFrom nextTag rest

/-- A trace from `State.initial` whose tag references are in scope. -/
def AdmittedTrace (actions : List Action) : Prop := admittedFrom 1 actions = true

/-- Execute actions in order, retaining observations before the first fault. For runs
from `State.initial`, use `AdmittedTrace` to check that the actions refer to issued tags. -/
def run (state : State) : List Action → List Observation × Except Fault State
  | [] => ([], .ok state)
  | action :: rest =>
    match step state action with
    | .error fault => ([], .error fault)
    | .ok (observation, next) =>
      let (observations, outcome) := run next rest
      (observation :: observations, outcome)

end Silmaril.Semantics.Rust.StackedBorrows

module

/-!
# RustBelt's sequential `Cell` example

Ralf Jung, Jacques-Henri Jourdan, Robbert Krebbers, and Derek Dreyer, *RustBelt: Securing
the Foundations of the Rust Programming Language*, POPL 2018,
<https://doi.org/10.1145/3158154>.
The authors' [paper PDF](https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf) has
SHA-256 `cadcc31e287cdb19b9faeffd807d85496c235b45259a16f9c1ac3a8acfad5cd9`.

## Semantics and paper correspondence

- **Ordinary shared words (§4.3, §5.3 Fig. 5):** `Slot.ordinary` permits `Operation.read`
  (returning a copy of the `Word`) and rejects direct writes (`Fault.writeThroughShared`) and
  `Cell` operations (`Fault.expectedCell`).
- **`Cell<i32>` interior mutability (§2.5.1, §6.1 Fig. 6):** `Slot.cell` permits
  `Operation.get` (returning the stored `Word` by value, never a reference into the cell) and
  `Operation.set` (replacing the stored `Word` and returning `Observation.unit`), while
  rejecting direct writes (`Fault.writeThroughShared`) and ordinary reads
  (`Fault.expectedOrdinary`).
- **Aliasing and steps:** `State.handles` maps handle indices to store locations so distinct
  handles may alias the same `Slot` (modeling `let c2 = c1` in §2.5.1). Each `step` resolves
  the handle and slot before dispatching on the operation, so unresolved handles and dangling
  locations report `unknownHandle`/`missingSlot` even for `.write`. `run` executes left to
  right and returns the first fault (without partial observations) or the final state and full
  observation list.

## Assumptions, caveats, and differences from the paper and Rust/Miri

- **Fixed store and whole-call steps:** the model uses pre-allocated `BitVec 32` slots
  (following the paper's `i32` example) and a caller-supplied handle table. Each `get`/`set`
  call is a single atomic step exposing only its return value; `Cell::new`, `Cell::into_inner`,
  allocation/deallocation, lifetimes, borrow checking, `Copy` bounds, and `λRust`'s internal
  library code are outside this fragment.
- **Sequentiality and scope of proof:** `Cell`'s thread confinement (`!Sync`, §6.1 Fig. 6) is
  assumed by modeling a single sequential thread rather than enforced by separation-logic
  thread tokens. There is no formal connection here to RustBelt's Iris model or to Miri.

## Proofs vs. tests and running examples

`Silmaril.Semantics.Rust.RustBelt.Thms` proves two general preservation theorems
(`step_preserves_ordinary` and `admittedTrace_preserves_ordinary`, with proofs in
`Silmaril.Proofs.Semantics.Rust.RustBelt.Cell`). `Silmaril.Semantics.Rust.RustBelt.Tests`
contains kernel-checked concrete trace examples (`rfl`), including the §2.5.1 two-handle
`Cell` example and all five fault cases. Run with:

```sh
lake build --wfail +Silmaril.Semantics.Rust.RustBelt.Tests
```

## Current scope

Standalone sequential model-local API; typed-import and shared IR/RVSDG wiring are follow-up
work.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt

/-- 32-bit word payload, matching the `i32` value in RustBelt §2.5.1. -/
abbrev Word := BitVec 32

/-- An abstract index into the store. -/
abbrev Location := Nat

/-- An index into the shared handle table. -/
abbrev Handle := Nat

/-- A store slot tagged by its shared interface: ordinary read-only word or `Cell`. -/
inductive Slot where
  | ordinary (value : Word)
  | cell (value : Word)
  deriving DecidableEq, Repr

/-- Fixed store of tagged slots together with a shared-handle table. -/
structure State where
  /-- Distinct handle indices may name the same location. -/
  handles : List Location
  slots : List Slot
  deriving DecidableEq, Repr

/-- Read-only view of the ordinary slots, indexed by location. -/
def State.ordinaryWord (state : State) (location : Location) : Option Word :=
  match state.slots[location]? with
  | some (.ordinary value) => some value
  | _ => none

/-- Candidate operation invoked through a shared handle. -/
inductive Operation where
  | read
  | get
  | set (value : Word)
  /-- An attempted direct write through a shared handle. -/
  | write (value : Word)
  deriving DecidableEq, Repr

/-- One step's target handle and requested operation. -/
structure Action where
  handle : Handle
  operation : Operation
  deriving DecidableEq, Repr

/-- Observable return value of a successful step. -/
inductive Observation where
  | value (word : Word)
  | unit
  deriving DecidableEq, Repr

/-- Model-level rejections for unresolved handles or disallowed operations. -/
inductive Fault where
  | unknownHandle (handle : Handle)
  | missingSlot (location : Location)
  | expectedOrdinary (handle : Handle)
  | expectedCell (handle : Handle)
  | writeThroughShared (handle : Handle)
  deriving DecidableEq, Repr

/-- Resolve the handle and slot before checking the operation. A fault has no
successor state. Successful reads return a copy and successful sets return unit. -/
def step (state : State) (action : Action) : Except Fault (State × Observation) :=
  match state.handles[action.handle]? with
  | none => .error (.unknownHandle action.handle)
  | some location =>
    match state.slots[location]? with
    | none => .error (.missingSlot location)
    | some slot =>
      match action.operation, slot with
      | .read, .ordinary value | .get, .cell value => .ok (state, .value value)
      | .set value, .cell _ =>
        .ok ({ state with slots := state.slots.set location (.cell value) }, .unit)
      | .write _, _ => .error (.writeThroughShared action.handle)
      | .read, .cell _ => .error (.expectedOrdinary action.handle)
      | .get, .ordinary _ | .set _, .ordinary _ => .error (.expectedCell action.handle)

/-- Execute a sequence from left to right, returning its final state and one
observation per action on success, or the first fault. -/
def run (state : State) : List Action → Except Fault (State × List Observation)
  | [] => .ok (state, [])
  | action :: rest =>
    match step state action with
    | .error fault => .error fault
    | .ok (next, observation) =>
      match run next rest with
      | .error fault => .error fault
      | .ok (final, observations) => .ok (final, observation :: observations)

/-- A finite sequence is admitted with the given final state and observations
when every action succeeds in the state produced by its predecessor. -/
def AdmittedTrace (initial : State) (actions : List Action) (final : State)
    (observations : List Observation) : Prop :=
  run initial actions = .ok (final, observations)

end Silmaril.Semantics.Rust.RustBelt

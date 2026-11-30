module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Retag.Defs

/-!
# POPL 2020 allocation and call lifecycle

The state and events follow the frozen Coq archive, tag `popl20` at
`1e98a4b8b70684247390b3cfee5c68b1a889ab30`.
[Locations and IDs](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang_base.v#L19)
use positive blocks, signed scalar offsets and two independent natural counters.
The [base rules](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/expr_semantics.v#L309)
and [instrumented rules](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/bor_semantics.v#L377)
synchronize on the event. At this layer the exit payload is an already evaluated value.

Allocation selects its block from the scalar heap domain. The archive pins Iris at
`aa7871c78035e3b23650f40291096293b5a4b50b`, which pins stdpp at
`9041e6d88e710822fd239f690bf51985d9569d17`. The latter's
[`positive_infinite`](https://gitlab.mpi-sws.org/iris/stdpp/blob/9041e6d88e710822fd239f690bf51985d9569d17/theories/infinite.v#L112)
takes the maximum of 1 and the successors of the occupied positive blocks. Taking
that maximum over heap keys gives the same result because repeating a block leaves
the maximum unchanged. The heap and borrow map receive the same range starting at
offset zero. A zero-width allocation still consumes the next pointer ID.

Call entry pushes the next call ID. Exit requires the matching head, including
when that head is the only active call. Both operations leave protector fields in
place. Protection is tested against the resulting active-call list.

[`state_wf'` and initial state](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/defs.v#L38)
supply the invariant used by the lifecycle preservation proofs.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- The source block selector, expressed in the predecessor representation of `Block`. -/
def Heap.freshBlock (heap : Heap) : Block :=
  ⟨heap.inner.lift (fun map => map.keys.foldr (fun loc n => max (loc.block.predecessor + 1) n) 0)
    (fun _ _ same => same.keys_perm.foldr_eq' (by intros; apply Nat.max_left_comm) 0)⟩

/-- The initializer shared by the scalar and borrow allocation rules. -/
def Memory.initializeAllocation (memory : Memory) (base : Location) (size nextTag : Nat) :
    Memory :=
  ⟨writeMem memory.heap base (List.replicate size .poison),
    memory.stacks.insertMany
      ((base.range size).map fun loc => (loc, [⟨.unique, .tagged nextTag, none⟩]))⟩

/-- Pointwise form of Coq's `init_mem` and `init_stacks`, including their frame. -/
def AllocationCells (before after : Memory) (base : Location) (size nextTag : Nat) : Prop :=
  ∀ loc,
    after.heap[loc]? = (if loc ∈ base.range size then some .poison else before.heap[loc]?) ∧
    after.stacks[loc]? =
      (if loc ∈ base.range size then some [⟨.unique, .tagged nextTag, none⟩]
       else before.stacks[loc]?)

structure State where
  memory : Memory
  calls : ActiveCalls
  nextTag : Nat
  nextCall : CallId

def State.initial : State := ⟨⟨∅, ∅⟩, [0], 0, 1⟩

def State.allocate (state : State) (ty : PointeeType) : Location × Tag × State :=
  let base : Location := ⟨state.memory.heap.freshBlock, 0⟩
  (base, .tagged state.nextTag,
    { state with
      memory := state.memory.initializeAllocation base ty.size state.nextTag
      nextTag := state.nextTag + 1 })

def State.initCall (state : State) : CallId × State :=
  (state.nextCall, { state with calls := state.nextCall :: state.calls, nextCall := state.nextCall + 1 })

def State.endCall (state : State) (call : CallId) : Option State :=
  match state.calls with
  | [] => none
  | head :: rest => if call = head then some { state with calls := rest } else none

inductive LifecycleEvent where
  | alloc (base : Location) (tag : Tag) (ty : PointeeType)
  | initCall (call : CallId)
  | endCall (call : CallId) (value : Value)

/-- Execute a state transition at the boundary where the expression rule supplies the event. -/
def State.runLifecycle (state : State) : LifecycleEvent → Option State
  | .alloc base tag ty =>
    let (fresh, initialTag, after) := state.allocate ty
    if base = fresh ∧ tag = initialTag then some after else none
  | .initCall call =>
    let (fresh, after) := state.initCall
    if call = fresh then some after else none
  | .endCall call _ => state.endCall call

/-- State projection of the three synchronized base and instrumented rules. -/
inductive LifecycleStep (before : State) : LifecycleEvent → State → Prop where
  | alloc (ty : PointeeType) (memory : Memory)
      (cells : AllocationCells before.memory memory ⟨before.memory.heap.freshBlock, 0⟩
        ty.size before.nextTag) :
      LifecycleStep before (.alloc ⟨before.memory.heap.freshBlock, 0⟩ (.tagged before.nextTag) ty)
        ⟨memory, before.calls, before.nextTag + 1, before.nextCall⟩
  | initCall :
      LifecycleStep before (.initCall before.nextCall)
        ⟨before.memory, before.nextCall :: before.calls, before.nextTag, before.nextCall + 1⟩
  | endCall (call : CallId) (value : Value) (rest : ActiveCalls) (top : before.calls = call :: rest) :
      LifecycleStep before (.endCall call value) ⟨before.memory, rest, before.nextTag, before.nextCall⟩

/-- Coq's item bounds compare pointer tags and protector IDs to distinct counters. -/
def Item.bounded (item : Item) (nextTag : Nat) (nextCall : CallId) : Prop :=
  (match item.tag with | .tagged id => id < nextTag | .untagged => True) ∧
  (match item.protector with | some call => call < nextCall | none => True)

/-- The six fields of Coq's `state_wf'`. The active-call list may be empty. -/
structure State.Wf (state : State) : Prop where
  domains : ∀ loc : Location, (state.memory.heap[loc]?).isSome ↔ (state.memory.stacks[loc]?).isSome
  heapTags : ∀ (loc target : Location) (id : Nat), state.memory.heap[loc]? = some (.ptr target (.tagged id)) →
    id < state.nextTag
  stackItems : ∀ (loc : Location) (stack : Stack), state.memory.stacks[loc]? = some stack →
    (∀ item ∈ stack, item.bounded state.nextTag state.nextCall) ∧ (taggedIds stack).Nodup
  stackNonempty : ∀ (loc : Location) (stack : Stack), state.memory.stacks[loc]? = some stack → stack ≠ []
  callsNodup : state.calls.Nodup
  callsBounded : ∀ call ∈ state.calls, call < state.nextCall

end Silmaril.Semantics.Rust.StackedBorrows.POPL20

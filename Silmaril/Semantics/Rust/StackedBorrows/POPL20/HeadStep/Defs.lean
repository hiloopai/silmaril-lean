module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Defs

/-!
# POPL 2020 synchronized memory head rules

The seven memory rules synchronize a scalar rule and a borrow rule on the same
event. The source defines the
[event fields](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang_base.v#L301)
and [value and place forms](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang_base.v#L242)
in `lang_base.v`.
The rule premises follow
[`mem_expr_step`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/expr_semantics.v#L309)
and [`bor_step`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/bor_semantics.v#L379)
at the frozen `popl20` commit. The enclosing
[`HeadImpureS`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang.v#L331)
emits a singleton event list and spawns no expressions. `HeadExpr` represents
these head forms with an opaque body for call entry. Inverting
`to_result e = Some (ValR v)` gives `e = Val v`, which is built into the exit redex.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- The source's `tag_included` compares only tagged IDs to the pointer counter. -/
def Tag.Included (tag : Tag) (nextTag : Nat) : Prop :=
  match tag with
  | .tagged id => id < nextTag
  | .untagged => True

/-- The `BOR` premise of `CopyIS` and `WriteIS` concerns pointers in the value. -/
def ValueTagsIncluded (value : Value) (nextTag : Nat) : Prop :=
  ∀ target tag, Scalar.ptr target tag ∈ value → tag.Included nextTag

inductive HeadExpr (Body : Type) where
  | value (value : Value)
  | place (base : Location) (tag : Tag) (ty : PointeeType)
  | alloc (ty : PointeeType)
  | initCall (body : Body)
  | continuation (body : Body)
  | endCall (value : Value)
  | copy (base : Location) (tag : Tag) (ty : PointeeType)
  | write (base : Location) (tag : Tag) (ty : PointeeType) (value : Value)
  | free (base : Location) (tag : Tag) (ty : PointeeType)
  | retag (base : Location) (parent : Tag) (pointer : PointerKind) (ty : PointeeType)
      (kind : RetagKind)

inductive HeadEvent where
  | lifecycle (event : LifecycleEvent)
  | copy (base : Location) (tag : Tag) (ty : PointeeType) (value : Value)
  | write (base : Location) (tag : Tag) (ty : PointeeType) (value : Value)
  | free (base : Location) (tag : Tag) (ty : PointeeType)
  | retag (base : Location) (parent tag : Tag) (pointer : PointerKind) (ty : PointeeType)
      (kind : RetagKind)

/-- The state, event and head expression results of the paired memory rules. -/
inductive MemoryHeadStep {Body : Type} (before : State) :
    HeadExpr Body → HeadEvent → State → HeadExpr Body → Prop where
  | alloc {base tag ty after}
      (step : LifecycleStep before (.alloc base tag ty) after) :
      MemoryHeadStep before (.alloc ty) (.lifecycle (.alloc base tag ty)) after (.place base tag ty)
  | initCall {call after} (body : Body)
      (step : LifecycleStep before (.initCall call) after) :
      MemoryHeadStep before (.initCall body) (.lifecycle (.initCall call)) after (.continuation body)
  | endCall {call value after}
      (step : LifecycleStep before (.endCall call value) after) :
      MemoryHeadStep before (.endCall value) (.lifecycle (.endCall call value)) after (.value value)
  | copy {base tag ty value stacks}
      (read : readMem before.memory.heap base ty.size = some value)
      (access : memoryAccess before.memory.stacks base ty.size .read tag before.calls = some stacks)
      (bound : ValueTagsIncluded value before.nextTag) :
      MemoryHeadStep before (.copy base tag ty) (.copy base tag ty value)
        { before with memory := { before.memory with stacks } } (.value value)
  | write {base tag ty value stacks}
      (length : value.length = ty.size)
      (defined : ∀ i : Nat, i < value.length → (before.memory.heap[base.shift i]?).isSome)
      (access : memoryAccess before.memory.stacks base ty.size .write tag before.calls = some stacks)
      (bound : ValueTagsIncluded value before.nextTag) :
      MemoryHeadStep before (.write base tag ty value) (.write base tag ty value)
        { before with memory := ⟨writeMem before.memory.heap base value, stacks⟩ } (.value [.poison])
  | free {base tag ty stacks}
      (exactBlock : ∀ loc : Location, loc.block = base.block →
        ((before.memory.heap[loc]?).isSome ↔ loc ∈ base.range ty.size))
      (access : memoryDeallocated before.memory.stacks base ty.size tag before.calls = some stacks) :
      MemoryHeadStep before (.free base tag ty) (.free base tag ty)
        { before with memory := ⟨freeMem before.memory.heap base ty.size, stacks⟩ } (.value [.poison])
  | retag {base parent tag pointer ty kind call rest stacks counter}
      (top : before.calls = call :: rest)
      (retag : retagTyped before.memory.stacks before.nextTag before.calls call base parent kind
        pointer ty = some (tag, stacks, counter)) :
      MemoryHeadStep before (.retag base parent pointer ty kind) (.retag base parent tag pointer ty kind)
        { before with memory := { before.memory with stacks }, nextTag := counter }
        (.value [.ptr base tag])

end Silmaril.Semantics.Rust.StackedBorrows.POPL20

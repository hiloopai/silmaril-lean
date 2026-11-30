module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Defs

/-!
# POPL 2020 typed retagging

The six constructors, scalar sizes and Freeze test are from the frozen artifact's
[`type.v`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/type.v#L17).
This is the artifact's total, abstract layout, with no alignment or padding computation.
`FixedSize` supplies an opaque frozen width. Every pointer field occupies one scalar and
its pointee is skipped. There is no unknown-layout constructor or failure in `tsize`.
A sum has a discriminant scalar, even with no variants. The freeze visitor does not
inspect the active variant or the heap. A non-Freeze union or sum is unfrozen across its
entire width, including the sum discriminant.

[`bor_semantics.v`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/bor_semantics.v#L164)
visits runs from low to high offsets, applying `reborrowN` from high to low within
each run. The run widths are computed before executing any callback. This preserves the
ordered callback sequence, including zero-width calls. The pointwise mask forgets those
boundaries. Only shared references and const raw pointers use the visitor.

An unqualified raw pointer skips retagging. A qualified zero-sized pointee leaves the
tag, stacks and counter intact. For the instrumented rule, the active call stack must
still be nonempty. A positive-sized qualified retag increments the pointer counter
once, even for raw pointers. Function-entry protectors apply only to references.
The heap, pointer location, active calls and call counter are unchanged by
[`RetagBS`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/expr_semantics.v#L345)
and [`RetagIS`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/bor_semantics.v#L411).
The expression rule supplies a pointer scalar. The underlying reborrow checks the
borrow stacks, with no additional scalar-heap bounds check. The pointer counter and active calls
are inputs here. Their bounds and freshness are global state invariants of the step semantics.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

inductive PointeeType where
  | fixedSize (size : Nat)
  | reference (kind : PointerKind) (pointee : PointeeType)
  | unsafeCell (contents : PointeeType)
  | union (fields : List PointeeType)
  | product (fields : List PointeeType)
  | sum (variants : List PointeeType)

mutual
  /-- Coq `tsize`, in scalars. -/
  def PointeeType.size : PointeeType → Nat
    | .fixedSize n => n
    | .reference .. => 1
    | .unsafeCell ty => ty.size
    | .union fields => maxSize fields
    | .product fields => productSize fields
    | .sum variants => 1 + maxSize variants
  termination_by structural ty => ty

  def PointeeType.maxSize : List PointeeType → Nat
    | [] => 0
    | ty :: rest => max ty.size (maxSize rest)
  termination_by structural fields => fields

  def PointeeType.productSize : List PointeeType → Nat
    | [] => 0
    | ty :: rest => ty.size + productSize rest
  termination_by structural fields => fields
end

mutual
  /-- Coq `is_freeze`. Reference targets are irrelevant to the containing layout. -/
  def PointeeType.isFreeze : PointeeType → Bool
    | .fixedSize _ | .reference .. => true
    | .unsafeCell _ => false
    | .union fields | .product fields | .sum fields => allFreeze fields
  termination_by structural ty => ty

  def PointeeType.allFreeze : List PointeeType → Bool
    | [] => true
    | ty :: rest => ty.isFreeze && allFreeze rest
  termination_by structural fields => fields
end

structure FreezeRun where
  size : Nat
  frozen : Bool
  deriving DecidableEq, Repr

/-- The pointwise view of a run sequence. Zero-width callbacks have no offsets. -/
def FreezeRun.mask (runs : List FreezeRun) : List Bool :=
  runs.flatMap fun run => List.replicate run.size run.frozen

def FreezeRun.unsafeRuns (pending size : Nat) : List FreezeRun × Nat :=
  ([⟨pending, true⟩, ⟨size, false⟩], 0)

mutual
  /-- Accumulate the still-pending frozen width and emit both callbacks at an unfrozen
  region, mirroring `visit_freeze_sensitive'` and `unsafe_action`. -/
  def PointeeType.visitFreeze (pending : Nat) : PointeeType → List FreezeRun × Nat
    | .fixedSize n => ([], pending + n)
    | .reference .. => ([], pending + 1)
    | .unsafeCell ty => FreezeRun.unsafeRuns pending ty.size
    | .union fields =>
      let ty := PointeeType.union fields
      if ty.isFreeze then ([], pending + ty.size) else FreezeRun.unsafeRuns pending ty.size
    | .product fields =>
      let ty := PointeeType.product fields
      if ty.isFreeze then ([], pending + ty.size) else visitFields pending fields
    | .sum variants =>
      let ty := PointeeType.sum variants
      if ty.isFreeze then ([], pending + ty.size) else FreezeRun.unsafeRuns pending ty.size
  termination_by structural ty => ty

  def PointeeType.visitFields (pending : Nat) : List PointeeType → List FreezeRun × Nat
    | [] => ([], pending)
    | ty :: rest =>
      let (first, pending') := ty.visitFreeze pending
      let (later, pending'') := visitFields pending' rest
      (first ++ later, pending'')
  termination_by structural fields => fields
end

/-- The callback sequence of Coq `visit_freeze_sensitive`, including its final flush. -/
def PointeeType.freezeRuns (ty : PointeeType) : List FreezeRun :=
  let (runs, pending) := ty.visitFreeze 0
  runs ++ [⟨pending, true⟩]

/-- Coq `reborrow` runs the freeze visitor only for shared and const raw reborrows.
The boolean on any uniform run is immaterial to its permission. -/
def PointeeType.reborrowRuns (ty : PointeeType) (kind : ReborrowKind) : List FreezeRun :=
  match kind with
  | .sharedRef | .rawRef false => ty.freezeRuns
  | .uniqueRef _ | .rawRef true => [⟨ty.size, true⟩]

/-- Interpret the callbacks in order, retaining zero-width callbacks. -/
def applyFreezeRuns {A : Type} (act : A → Location → Nat → Bool → Option A) :
    List FreezeRun → Location → A → Option A
  | [], _, a => some a
  | run :: rest, base, a => do
    let after ← act a base run.size run.frozen
    applyFreezeRuns act rest (base.shift run.size) after

def visitFreezeSensitive {A : Type} (base : Location) (ty : PointeeType)
    (act : A → Location → Nat → Bool → Option A) (a : A) : Option A :=
  applyFreezeRuns act ty.freezeRuns base a

/-- Coq `reborrow`, composed of the existing uniform `reborrowRange` operations. -/
def reborrowTyped (stacks : Stacks) (base : Location) (ty : PointeeType)
    (parent newTag : Tag) (kind : ReborrowKind) (protector : Option CallId)
    (calls : ActiveCalls) : Option Stacks :=
  applyFreezeRuns (fun a loc size frozen =>
    reborrowRange a loc size parent ⟨kind.permission frozen, newTag, protector⟩ calls)
    (ty.reborrowRuns kind) base stacks

/-- The local grant and exact output at every classified offset, with a frame for all
other locations. The effective mask for a typed reborrow comes from its actual runs. -/
def ReborrowPointwise (stacks after : Stacks) (base : Location) (mask : List Bool)
    (parent newTag : Tag) (kind : ReborrowKind) (protector : Option CallId)
    (calls : ActiveCalls) : Prop :=
  (∀ i : Nat, i < mask.length → ∃ stack result,
    stacks[base.shift i]? = some stack ∧ after[base.shift i]? = some result ∧
      GrantRel stack parent ⟨kind.permission (mask[i]?.getD true), newTag, protector⟩ calls result) ∧
  (∀ loc, loc ∉ base.range mask.length → after[loc]? = stacks[loc]?)

/-- Coq `retag`, including `retag_ref`'s zero-size branch. Its caller supplies the current
active call. The plan is shared with `retag1`. -/
def retagTyped (stacks : Stacks) (nextTag : Nat) (calls : ActiveCalls) (currentCall : CallId)
    (base : Location) (parent : Tag) (kind : RetagKind) (pointer : PointerKind)
    (ty : PointeeType) : Option (Tag × Stacks × Nat) :=
  match retagPlan nextTag currentCall kind pointer with
  | none => some (parent, stacks, nextTag)
  | some (newTag, refKind, protector) =>
    if ty.size = 0 then some (parent, stacks, nextTag)
    else do
      let after ← reborrowTyped stacks base ty parent newTag refKind protector calls
      return (newTag, after, nextTag + 1)

/-- Memory and pointer-tag effect of `RetagBS` synchronized with `RetagIS`.
The call head is required even if the retag itself skips the pointer or has zero size. -/
def retagMemory (memory : Memory) (nextTag : Nat) (calls : ActiveCalls)
    (base : Location) (parent : Tag) (kind : RetagKind) (pointer : PointerKind)
    (ty : PointeeType) : Option (Tag × Memory × Nat) := do
  let currentCall ← calls.head?
  let (tag, stacks, counter) ← retagTyped memory.stacks nextTag calls currentCall
    base parent kind pointer ty
  return (tag, { memory with stacks }, counter)

end Silmaril.Semantics.Rust.StackedBorrows.POPL20

module

/-!
# Sequential one-location Tree Borrows

Neven Villani, Johannes Hostert, Derek Dreyer, and Ralf Jung, *Tree Borrows* (PLDI 2025),
<https://doi.org/10.1145/3735592>.

## Semantics and rule correspondence

- **Tree and access direction (§2.1):** each `Tag` is a path from `Tag.root` (`[]`); a retag
  appends a fresh child index. `accessRelation node via` classifies `node` as `.local` when
  `node` is a prefix of `via` (i.e. `via` itself or an ancestor) and `.foreign` otherwise.
- **Permissions and entry states (Fig. 1, §§2.2–2.3):** `State.initial` creates the root tag
  in `Permission.unique`. A `.mutable` retag enters in `.reserved` and a `.shared` retag
  enters in `.frozen`.
- **Transitions (Fig. 1):** `transition` implements the 16 unprotected, non-interior-mutable
  edges (`none` denotes the error state `E`).
- **Implicit read on retag (§3.2):** `State.step` on `.retag parent kind` inserts the fresh
  child and runs `applyAccess fresh .read` across the tree without emitting a byte-read
  observation. Because a local read is a no-op on `.reserved` and `.frozen` and the ancestors
  of `fresh` are `parent` and its ancestors, this has the same effect on existing nodes as
  performing the implicit read via `parent` before insertion.

## Assumptions, caveats, and differences from the paper and Miri

- **Single initialized byte:** the state models one allocated, initialized `UInt8` byte and
  every reference covers that byte. Out-of-range locations and lazy/first-use permission
  initialization (§3.2) are absent.
- **Outside this fragment (vs. paper and Miri):** interior mutability / `UnsafeCell` and
  `ReservedIM` (§2.4, Fig. 1), protectors (`Prot`, §§3.1–3.2, Fig. 2), protector-end implicit
  accesses (§3.2), multi-byte allocations and deallocation, and distinct raw-pointer retags
  (aliases reuse an existing tag directly as in §2.3).
- **Faults and encapsulation:** `Fault.unknownTag` is a model-level input fault for any tag
  absent from the tree. When multiple nodes would reach `E` on one access, `applyAccess`
  reports the first failing node in reverse creation order. `State.run` stops at the first
  fault and discards prefix observations. `State.mk` and `State.permissions` are `private`,
  so states constructed from `State.initial` via `step`/`run` preserve tag uniqueness and
  monotonic growth.

## Proofs vs. tests and running examples

`Silmaril.Semantics.Rust.TreeBorrows.Thms` contains kernel-checked theorems characterizing
`accessRelation` and the error edges of `transition`. `Silmaril.Semantics.Rust.TreeBorrows.Checks`
contains 10 `#guard` executable replay regressions evaluated at elaboration time (covering
§2.2 Examples 7 and 8, ancestor effects, implicit-read freezing, and fault cases). Run with:

```sh
lake build --wfail +Silmaril.Semantics.Rust.TreeBorrows.Checks
```

## Current scope

Standalone one-location model; typed-import institution and shared IR/RVSDG wiring are
follow-up work.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows

/-- A path from the root. Each retag appends a fresh child identifier. -/
abbrev Tag := List Nat

/-- The root tag of the borrow tree, representing the initial allocation. -/
def Tag.root : Tag := []

/-- Unprotected, non-interior-mutable permissions from Fig. 1 (excluding `E`, modeled as `none`). -/
inductive Permission where
  | reserved
  | unique
  | frozen
  | disabled
  deriving BEq, DecidableEq, Repr

/-- Memory access kind at the single byte. -/
inductive Access where
  | read
  | write
  deriving DecidableEq, Repr

/-- The direction of an access as seen by the node whose permission is updated. -/
inductive AccessRelation where
  | local
  | foreign
  deriving DecidableEq, Repr

/-- Reference kind for an unprotected retag (`&mut` enters `reserved`; `&` enters `frozen`). -/
inductive BorrowKind where
  | mutable
  | shared
  deriving Repr

/-- Single-location actions: byte read, byte write, or unprotected retag from a parent tag. -/
inductive Action where
  | read (via : Tag)
  | write (via : Tag) (value : UInt8)
  | retag (parent : Tag) (kind : BorrowKind)
  deriving Repr

/-- Observable result of a successful action. -/
inductive Observation where
  | read (value : UInt8)
  | written
  | retagged (fresh : Tag)
  deriving BEq, Repr

/-- Explicit fault: either an unknown tag or a transition to `E` at `atTag`. -/
inductive Fault where
  | unknownTag (tag : Tag)
  | permissionDenied (atTag : Tag) (permission : Permission)
  deriving BEq, Repr

/-- One byte and the existing tags' permissions, stored in reverse creation order. -/
structure State where
  private mk ::
  value : UInt8
  private permissions : List (Tag × Permission)

/-- Figure 1 starts the root in `Unique`. -/
def State.initial (value : UInt8) : State :=
  ⟨value, [(Tag.root, .unique)]⟩

/-- Look up the current permission of `tag`, or `none` if `tag` is not in the tree. -/
def State.permission (s : State) (tag : Tag) : Option Permission :=
  (s.permissions.find? (fun entry => entry.1 == tag)).map Prod.snd

/-- An access is local to the node itself and every ancestor of the accessed tag (§2.1). -/
@[expose] def accessRelation (node via : Tag) : AccessRelation :=
  if node.isPrefixOf via then .local else .foreign

/-- The unprotected transitions for a byte without interior mutability (Fig. 1).
`none` denotes an edge to `E`. -/
@[expose] def transition : AccessRelation → Access → Permission → Option Permission
  | .foreign, .write, _ => some .disabled
  | .foreign, .read, .unique => some .frozen
  | .foreign, .read, permission => some permission
  | .local, _, .disabled => none
  | .local, .write, .frozen => none
  | .local, .write, .reserved => some .unique
  | .local, _, permission => some permission

private def State.applyAccess (s : State) (via : Tag) (access : Access) : Except Fault State := do
  if (s.permission via).isNone then
    throw (.unknownTag via)
  let permissions ← s.permissions.mapM fun (tag, permission) =>
    match transition (accessRelation tag via) access permission with
    | some next => pure (tag, next)
    | none => throw (.permissionDenied tag permission)
  return { s with permissions }

private def BorrowKind.initialPermission : BorrowKind → Permission
  | .mutable => .reserved
  | .shared => .frozen

/-- A successful action returns a new state and one observation. A retag inserts a child
and applies the implicit read via that child without reporting a byte read (§3.2).
A failed action returns only a fault. If several nodes would reach `E`, the diagnostic
names the first visited node in reverse creation order. `unknownTag` is a model-level
input fault for any read, write or retag parent outside the current tree. -/
def State.step (s : State) : Action → Except Fault (State × Observation)
  | .read via => do
      let next ← s.applyAccess via .read
      return (next, .read s.value)
  | .write via value => do
      let next ← s.applyAccess via .write
      return ({ next with value }, .written)
  | .retag parent kind => do
      if (s.permission parent).isNone then
        throw (.unknownTag parent)
      -- There is one entry per issued tag, and entries are never removed.
      let fresh := parent ++ [s.permissions.length]
      let extended := { s with permissions := (fresh, kind.initialPermission) :: s.permissions }
      let next ← extended.applyAccess fresh .read
      return (next, .retagged fresh)

/-- Replay in order and stop on the first fault. Successful observations occur in
action order. Faults carry no resulting state or prefix observations. -/
def State.run (s : State) : List Action → Except Fault (State × List Observation)
  | [] => .ok (s, [])
  | action :: rest => do
      let (next, observation) ← s.step action
      let (final, observations) ← next.run rest
      return (final, observation :: observations)

/-- A trace is admitted from a given state when every action succeeds. -/
def AdmittedTrace (s : State) (actions : List Action) : Prop :=
  ∃ final observations, s.run actions = .ok (final, observations)

end Silmaril.Semantics.Rust.TreeBorrows

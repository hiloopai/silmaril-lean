module

public import Init

/-!
# POPL 2020 Stacked Borrows at one location

Ralf Jung, Hoang-Hai Dang, Jeehoon Kang, and Derek Dreyer, *Stacked Borrows: An Aliasing
Model for Rust*, <https://doi.org/10.1145/3371109>. See §§6.2–6.3, Figs. 3–4, and the
technical appendix §1, Figs. 2–6.

- [Paper](https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf), SHA-256
  `a342838a2c5c566e0374cad1f583837ed9c8abb68b62ec5ecc076c469c5d3439`.
- [Appendix](https://plv.mpi-sws.org/rustbelt/stacked-borrows/appendix.pdf), SHA-256
  `30b01c304f1dd71099e070a6783217067e2c74363aaa9c1592c617261db5e0e2`.
- [Frozen Coq semantics](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/bor_semantics.v),
  tag `popl20` at commit `1e98a4b8b70684247390b3cfee5c68b1a889ab30`.

The list head is the top, as in the Coq artifact. For a stack of length `n`, top-first
index `i` corresponds to bottom-first paper index `n - 1 - i` for an item. The paper's
write boundary `j` is an insertion position, so the top-first cut is `n - j`.
`access1` returns the granting index in the input stack, like Coq. The paper's
`Access` returns only the new stack.

`none` represents a failed borrow check (an undefined operation in the paper).
Success returns borrow metadata only. The caller supplies the stack of the already
allocated location and the active calls, applies any scalar read/write, and deletes
the location after a successful `dealloc1`. `Untagged` matches only itself. Every active
protector counts for deallocation and write removal, even on a `Disabled` item, as
in the artifact. A read checks protectors only on the `Unique` items it would disable.

The grant and retag helpers follow the frozen artifact where it extends the appendix.
Insertion deduplicates an equal immediate neighbor, two-phase mutable references
receive `SharedRW`, and a performed raw retag advances the fresh counter.
`retag1` covers one location visited by a positive-sized pointee. The caller supplies
its freeze status, the fresh counter, and the current call (the head of the active
calls in Coq's `RetagIS`). Layout traversal, zero-sized retagging, allocation, call
entry/exit, scalar memory, and program behavior belong to the surrounding semantics.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

inductive Tag where
  | tagged (id : Nat)
  | untagged
  deriving DecidableEq, Repr

inductive Permission where
  | unique
  | sharedRW
  | sharedRO
  | disabled
  deriving DecidableEq, Repr

inductive AccessKind where
  | read
  | write
  deriving DecidableEq, Repr

abbrev CallId := Nat
abbrev ActiveCalls := List CallId

structure Item where
  permission : Permission
  tag : Tag
  protector : Option CallId := none
  deriving DecidableEq, Repr

/-- Borrow items ordered from top to bottom. -/
abbrev Stack := List Item

/-- Paper Fig. 3 `Grants` / Coq `grants`. -/
def Permission.grants : Permission → AccessKind → Bool
  | .disabled, _ | .sharedRO, .write => false
  | _, _ => true

def Item.matches (access : AccessKind) (tag : Tag) (item : Item) : Bool :=
  decide (item.tag = tag) && item.permission.grants access

/-- Coq `is_active_protector`. Permission does not affect the test. -/
def Item.isProtected (calls : ActiveCalls) (item : Item) : Bool :=
  match item.protector with
  | some call => decide (call ∈ calls)
  | none => false

/-- Coq `find_granting`, represented by the two sides of the granting item.
The old index is the length of the first component. -/
def findGranting (access : AccessKind) (tag : Tag) : Stack → Option (Stack × Item × Stack)
  | [] => none
  | item :: rest =>
    if item.matches access tag then some ([], item, rest)
    else (findGranting access tag rest).map fun (above, grantor, below) =>
      (item :: above, grantor, below)

/-- Coq `find_first_write_incompatible` on the prefix above the grantor.
The first component is the removed prefix, so its length is the cut index.
The second is the compatible suffix of that prefix. -/
def splitWrite (permission : Permission) (above : Stack) : Option (Stack × Stack) :=
  match permission with
  | .unique => some (above, [])
  | .sharedRW =>
    let upward := above.reverse
    let compatible := fun item : Item => decide (item.permission = .sharedRW)
    some ((upward.dropWhile compatible).reverse, (upward.takeWhile compatible).reverse)
  | .sharedRO | .disabled => none

/-- The permission update of Coq `replace_check`, with the guard supplied by `access1`. -/
def Item.afterRead (item : Item) : Item :=
  if item.permission = .unique then { item with permission := .disabled } else item

/-- Coq `access1` finds the topmost grantor and checks exactly the items
the access would disable or remove. -/
def access1 (stack : Stack) (access : AccessKind) (tag : Tag) (calls : ActiveCalls) :
    Option (Nat × Stack) := do
  let (above, grantor, below) ← findGranting access tag stack
  match access with
  | .read =>
    if above.any (fun it => decide (it.permission = .unique) && it.isProtected calls) then none
    else some (above.length, above.map Item.afterRead ++ grantor :: below)
  | .write =>
    let (removed, kept) ← splitWrite grantor.permission above
    if removed.any (Item.isProtected calls) then none
    else some (above.length, kept ++ grantor :: below)

/-- Coq `dealloc1` / appendix Fig. 3 `Dealloc`. A write grant and absence of all
active protectors suffice. Unit signals permission to delete the location. -/
def dealloc1 (stack : Stack) (tag : Tag) (calls : ActiveCalls) : Option Unit := do
  let _ ← findGranting .write tag stack
  if stack.any (Item.isProtected calls) then none else some ()

/-- The topmost matching item that grants this kind of access. -/
def FirstGrant (stack : Stack) (access : AccessKind) (tag : Tag)
    (above : Stack) (grantor : Item) (below : Stack) : Prop :=
  stack = above ++ grantor :: below ∧ grantor.matches access tag = true ∧
    ∀ item ∈ above, item.matches access tag = false

/-- A write through `Unique` cuts off every item above the grantor. A write
through `SharedRW` cuts at the bottommost incompatible item, keeping only
the contiguous compatible run adjacent to the grantor. -/
def WriteSplit (permission : Permission) (above removed kept : Stack) : Prop :=
  match permission with
  | .unique => above = removed ∧ kept = []
  | .sharedRW =>
    above = removed ++ kept ∧ (∀ item ∈ kept, item.permission = .sharedRW) ∧
      (removed = [] ∨ ∃ earlier boundary, removed = earlier ++ [boundary] ∧
        boundary.permission ≠ .sharedRW)
  | .sharedRO | .disabled => False

/-- Access as stack premises and exact result. The suffix at and below the
grantor is intact in both branches. -/
def AccessRel (stack : Stack) (access : AccessKind) (tag : Tag) (calls : ActiveCalls)
    (index : Nat) (result : Stack) : Prop :=
  ∃ above grantor below, FirstGrant stack access tag above grantor below ∧
    index = above.length ∧
    match access with
    | .read =>
      (∀ item ∈ above, item.permission = .unique → item.isProtected calls = false) ∧
        result = above.map Item.afterRead ++ grantor :: below
    | .write =>
      ∃ removed kept, WriteSplit grantor.permission above removed kept ∧
        (∀ item ∈ removed, item.isProtected calls = false) ∧
        result = kept ++ grantor :: below

/-- Coq `item_insert_dedup` inserts at the cut unless an immediate neighbor
is equal as a full item. -/
def insertDedup (stack : Stack) (item : Item) (cut : Nat) : Stack :=
  let right := stack[cut]?
  let left := match cut with
    | 0 => none
    | i + 1 => stack[i]?
  if left = some item ∨ right = some item then stack
  else stack.take cut ++ item :: stack.drop cut

/-- Coq `grant` / paper Fig. 4 `GrantTag`. A new `SharedRW` item inserts at the
write cut in the original stack. Other permissions perform the corresponding
access and insert at the top of its result. -/
def grant (stack : Stack) (parent : Tag) (item : Item) (calls : ActiveCalls) : Option Stack :=
  if item.permission = .sharedRW then do
    let (above, grantor, _) ← findGranting .write parent stack
    let (removed, _) ← splitWrite grantor.permission above
    return insertDedup stack item removed.length
  else do
    let access := if item.permission.grants .write then .write else .read
    let (_, result) ← access1 stack access parent calls
    return insertDedup result item 0

/-- A shared-RW grant needs only a granting item and the write cut. The other
grants require the corresponding access to succeed before insertion. -/
def GrantRel (stack : Stack) (parent : Tag) (item : Item) (calls : ActiveCalls)
    (result : Stack) : Prop :=
  if item.permission = .sharedRW then
    ∃ above grantor below removed kept,
      FirstGrant stack .write parent above grantor below ∧
      WriteSplit grantor.permission above removed kept ∧
      result = insertDedup stack item removed.length
  else
    ∃ index accessed,
      AccessRel stack (if item.permission.grants .write then .write else .read)
        parent calls index accessed ∧ result = insertDedup accessed item 0

inductive ReborrowKind where
  | uniqueRef (twoPhase : Bool)
  | sharedRef
  | rawRef (mutable : Bool)
  deriving DecidableEq, Repr

def ReborrowKind.permission (frozen : Bool) : ReborrowKind → Permission
  | .uniqueRef false => .unique
  | .uniqueRef true | .rawRef true => .sharedRW
  | .sharedRef | .rawRef false => if frozen then .sharedRO else .sharedRW

/-- One application of Coq `reborrowN` inside `reborrow`. The freeze bit gives
the classification of this location by the pointee layout. -/
def reborrow1 (stack : Stack) (parent newTag : Tag) (kind : ReborrowKind) (frozen : Bool)
    (protector : Option CallId) (calls : ActiveCalls) : Option Stack :=
  grant stack parent ⟨kind.permission frozen, newTag, protector⟩ calls

inductive RetagKind where
  | default
  | fnEntry
  | twoPhase
  | raw
  deriving DecidableEq, Repr

inductive PointerKind where
  | ref (mutable : Bool)
  | raw (mutable : Bool)
  | box
  deriving DecidableEq, Repr

/-- The tag, reborrow kind, and optional protector selected by Coq `retag`.
An unqualified raw pointer leaves the input state alone. -/
def retagPlan (nextTag : Nat) (currentCall : CallId) (kind : RetagKind)
    (pointer : PointerKind) : Option (Tag × ReborrowKind × Option CallId) :=
  let protector := if kind = .fnEntry then some currentCall else none
  match pointer with
  | .ref true => some (.tagged nextTag, .uniqueRef (decide (kind = .twoPhase)), protector)
  | .ref false => some (.tagged nextTag, .sharedRef, protector)
  | .box => some (.tagged nextTag, .uniqueRef false, none)
  | .raw mutable => if kind = .raw then some (.untagged, .rawRef mutable, none) else none

/-- Coq `retag` and the positive-sized branch of `retag_ref`, at one covered
location. Returns the pointer tag, new borrow stack, and next tag counter. -/
def retag1 (stack : Stack) (nextTag : Nat) (calls : ActiveCalls) (currentCall : CallId)
    (parent : Tag) (kind : RetagKind) (pointer : PointerKind) (frozen : Bool) :
    Option (Tag × Stack × Nat) :=
  match retagPlan nextTag currentCall kind pointer with
  | none => some (parent, stack, nextTag)
  | some (newTag, refKind, protector) => do
    let result ← reborrow1 stack parent newTag refKind frozen protector calls
    return (newTag, result, nextTag + 1)

end Silmaril.Semantics.Rust.StackedBorrows.POPL20

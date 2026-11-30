module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.Defs

/-!
# Ending protection on an activated tag

The source is the PLDI 2025 [frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip),
SHA-256 `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Paths are relative to `coq_artifact/simuliris/theories/tree_borrows/`.

`bor_semantics.v:480–500,547–553,839–878,970–977` computes a snapshot of
initialized protected tag/offset pairs, applies nonchildren-only accesses with
the old call set, and then removes the call. An initialized Active tag contributes
a write, and any other initialized tag contributes a read.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd

/-- At this byte the ending call has either no access or a single implicit write.
The local and cousin clauses are the cases of `parents_more_active` (with
Active implying initialized) and `no_active_cousins` used here, in `defs.v:31–49`. -/
structure ActivatedExit (tree : Tree) (calls : List CallId) (call : CallId)
    (writer : Option Tag) : Prop where
  snapshot : tree.protectorEndAccesses call = writer.toList.map (·, .write)
  localActive : ∀ via ∈ writer, ∀ node ∈ tree, node.tag <+: via →
    node.perm = ⟨.initialized, .active⟩
  noProtectedCousin : ∀ via ∈ writer, ∀ node ∈ tree, accessRelation node.tag via = .cousin →
    node.perm.init = .initialized → protectorActive calls node.protector = false

/-- The finite keys used to visit the sparse block and offset maps.
Repeated keys use the same snapshot and give the same patch. -/
structure EndPlan where
  blocks : List Block
  offsets : Block → List Int

/-- Only offsets with a scheduled access must be listed. An absent sparse entry
projects to a lazy permission and cannot schedule an access. -/
@[expose] def EndPlan.Covers (plan : EndPlan) (blocks : Sparse.Blocks) (call : CallId) : Prop :=
  ∀ b tree, blocks b = some tree → ∀ off,
    Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call ≠ [] →
    b ∈ plan.blocks ∧ off ∈ plan.offsets b

/-- The patch for a single offset. An empty snapshot leaves the sparse entries
alone. A failed implicit access aborts the transition. -/
@[expose] def endByte (tree : Tree) (calls : List CallId) (call : CallId) : Option (Option Tree) :=
  if (tree.protectorEndAccesses call).isEmpty then some none
  else (tree.endCall calls call).map (some ∘ Prod.fst)

/-- Each offset runs the initial snapshot's accesses on its own byte. In the
Rocq fold, accesses at different offsets change disjoint entries. At a visited
offset the result is materialized for every item, including strict descendants
whose effective permission was skipped by `nonchildren_only`. -/
@[expose] def endTree (tree : Sparse.Tree) (calls : List CallId) (call : CallId)
    (offsets : List Int) : Option Sparse.Tree := do
  let patches ← offsets.mapM fun off =>
    (endByte (tree.map (Sparse.Item.project off)) calls call).map (off, ·)
  pure (tree.mapIdx fun index item =>
    { item with entries := fun off =>
        match (patches.lookup off).join with
        | none => item.entries off
        | some next => next[index]?.map Node.perm })

/-- Visit an allocation if it exists. -/
@[expose] def endBlock (tree : Option Sparse.Tree) (calls : List CallId) (call : CallId)
    (offsets : List Int) : Option (Option Sparse.Tree) :=
  tree.mapM fun items => endTree items calls call offsets

/-- The sparse borrow and state updates of `EndCallIS`. The successful result
retains the heap and both freshness counters. The plan enumerates affected
keys as specified by `EndPlan.Covers`. -/
@[expose] def endCall (state : Sparse.State) (call : CallId) (plan : EndPlan) :
    Option Sparse.State := do
  if !state.calls.contains call then none else
    let patches ← plan.blocks.mapM fun b =>
      (endBlock (state.blocks b) state.calls call (plan.offsets b)).map (b, ·)
    pure { state with
      blocks := fun b => (patches.lookup b).getD (state.blocks b)
      calls := state.calls.filter (· != call) }

/-- Related optional allocations have a common domain and related sparse permissions. -/
@[expose] def BlockEqual (calls : List CallId) (source target : Option Sparse.Tree) : Prop :=
  match source, target with
  | none, none => True
  | some left, some right => ProtectedWrite.SparseTreeEqual calls .forwards left right
  | _, _ => False

/-- The existing forward sparse relation lifted over paired allocations. -/
@[expose] def BlocksEqual (calls : List CallId) (source target : Sparse.Blocks) : Prop :=
  ∀ b, BlockEqual calls (source b) (target b)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd

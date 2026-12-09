module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd

open ProtectedWrite

/-- The activated, single-access instance at one byte of
`trees_equal/trees_equal_endcall_law_2.v:231–247` and
`trees_equal/trees_equal_endcall_law.v:987–998`. The old forward relation
determines the target snapshot and transfers the source access conditions.
Both exits succeed, and the successors are related after removing the call. -/
theorem tree_endCall_match {calls : List CallId} {call : CallId}
    {source target : Tree} {writer : Option Tag} (active : call ∈ calls)
    (rel : TreeEqual calls .forwards source target)
    (shape : ActivatedExit source calls call writer) :
    ∃ source' target',
      source.endCall calls call = some (source', calls.filter (· != call)) ∧
      target.endCall calls call = some (target', calls.filter (· != call)) ∧
      TreeEqual (calls.filter (· != call)) .forwards source' target' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.tree_endCall_match active rel shape

/-- With all scheduled offsets covered, the sparse successor projects to the
one-byte protector end at every signed offset. The activated condition gives
at most one access per byte, so the fold order across tags and blocks is immaterial. -/
theorem endTree_projects {tree next : Sparse.Tree} {calls : List CallId} {call : CallId}
    {offsets : List Int} {writer : Int → Option Tag} (active : call ∈ calls)
    (shape : ∀ off, ActivatedExit (tree.map (Sparse.Item.project off)) calls call (writer off))
    (cover : ∀ off, Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call ≠ [] →
      off ∈ offsets)
    (step : endTree tree calls call offsets = some next) (off : Int) :
    Tree.endCall (tree.map (Sparse.Item.project off)) calls call =
      some (next.map (Sparse.Item.project off), calls.filter (· != call)) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.endTree_projects active shape cover step off

/-- Preserve the original explicit entries, including their absence, at any
offset omitted from the plan or with an empty snapshot. -/
theorem endTree_frame {tree next : Sparse.Tree} {calls : List CallId} {call : CallId}
    {offsets : List Int} {off : Int}
    (step : endTree tree calls call offsets = some next)
    (skip : off ∉ offsets ∨ Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call = []) :
    next.map (fun item => (item.info, item.entries off)) =
      tree.map (fun item => (item.info, item.entries off)) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.endTree_frame step skip

/-- The sparse state match for activated protector end. Both sides run their own
snapshots under the old call set, then remove the call. The result retains each
side's heap and counters and preserves the forward block invariant at every
offset. The plan covers the source snapshot. The initial relation and the source
shape imply the matching target snapshot and its access conditions.

`step_laws/steps_refl_endcall.v:25–94` additionally uses source pool safety,
an empty call ownership map, and the state and resource interpretations. -/
theorem endCall_match {source target : Sparse.State} {call : CallId} {plan : EndPlan}
    {writer : Block → Int → Option Tag}
    (active : call ∈ source.calls) (calls : source.calls = target.calls)
    (related : BlocksEqual source.calls source.blocks target.blocks)
    (cover : plan.Covers source.blocks call)
    (shape : ∀ b tree, source.blocks b = some tree →
      ∀ off, ActivatedExit (tree.map (Sparse.Item.project off)) source.calls call (writer b off)) :
    ∃ sl sr,
      endCall source call plan =
        some { source with blocks := sl, calls := source.calls.filter (· != call) } ∧
      endCall target call plan =
        some { target with blocks := sr, calls := source.calls.filter (· != call) } ∧
      BlocksEqual (source.calls.filter (· != call)) sl sr ∧
      (∀ b, b ∉ plan.blocks → sl b = source.blocks b ∧ sr b = target.blocks b) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.endCall_match active calls related cover shape

/-- Forward-related activated trees have the same scheduled keys. -/
theorem target_covers {source target : Sparse.Blocks} {calls : List CallId}
    {call : CallId} {plan : EndPlan} {writer : Block → Int → Option Tag}
    (related : BlocksEqual calls source target) (cover : plan.Covers source call)
    (shape : ∀ b tree, source b = some tree →
      ∀ off, ActivatedExit (tree.map (Sparse.Item.project off)) calls call (writer b off)) :
    plan.Covers target call :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.target_covers related cover shape

/-- Successful covering plans give the same block map, including explicit
permission entries. Extra visits with empty snapshots contribute no patch. -/
theorem accessAll_eq_of_covers {blocks left right : Sparse.Blocks} {calls : List CallId}
    {call : CallId} {p q : EndPlan} (hp : p.Covers blocks call) (hq : q.Covers blocks call)
    (hl : accessAll blocks calls call p = some left)
    (hr : accessAll blocks calls call q = some right) :
    left = right :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.accessAll_eq_of_covers hp hq hl hr

/-- A successful activated exit preserves disabled ancestors at the
projected byte, including when their witnessing cousin's call ends. -/
theorem disabled_after_endCall {tree next : Tree} {calls : List CallId} {call : CallId}
    {writer : Option Tag} {tag witness : Tag} (active : call ∈ calls)
    (shape : ProtectorEnd.ActivatedExit tree calls call writer)
    (step : tree.endCall calls call = some (next, calls.filter (· != call)))
    (disabled : ProtectedWrite.DisabledInPractice calls tree tag witness) :
    ProtectedWrite.DisabledInPractice (calls.filter (· != call)) next tag witness :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.disabled_after_endCall active shape step disabled

/-- An end-tree patch does not change the ordered numeric tags, paths,
protector descriptors, or lazy defaults. -/
theorem endTree_preserves_info {tree next : Sparse.Tree} {calls : List CallId} {call : CallId}
    {offsets : List Int} (step : ProtectorEnd.endTree tree calls call offsets = some next) :
    next.map Sparse.Item.info = tree.map Sparse.Item.info :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.endTree_preserves_info step

/-- A covering physical block fold is a successful end-block patch at
each block. Omitted blocks have empty snapshots at all offsets. -/
theorem accessAll_at {blocks next : Sparse.Blocks} {calls : List CallId} {call : CallId}
    {plan : ProtectorEnd.EndPlan} (cover : plan.Covers blocks call)
    (step : ProtectorEnd.accessAll blocks calls call plan = some next) (b : Block) :
    let offsets := if b ∈ plan.blocks then plan.offsets b else []
    ProtectorEnd.endBlock (blocks b) calls call offsets = some (next b) ∧
      ∀ tree, blocks b = some tree → ∀ off,
        Tree.protectorEndAccesses (tree.map (Sparse.Item.project off)) call ≠ [] → off ∈ offsets :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.accessAll_at cover step b

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd

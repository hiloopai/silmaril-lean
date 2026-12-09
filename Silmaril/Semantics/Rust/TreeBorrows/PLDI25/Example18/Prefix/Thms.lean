module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Write

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

/-- The singleton deallocation rule preserves physical well-formedness when
the heap cell is exactly the addressed allocation. -/
theorem free_preserves_wf {s : Sparse.State} {loc : Location}
    (wf : Source.StateWF s) (cell : SingletonCell s.heap loc) :
    Source.StateWF (freeCell s loc) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.free_preserves_wf wf cell

/-- A path prefix names the same item or a recorded ancestor in a unique-tag tree. -/
theorem child_or_self_of_prefix {tree : Sparse.Tree} (unique : (tree.map (·.info.tag)).Nodup)
    {parent child : Sparse.Item} (hp : parent ∈ tree) (hc : child ∈ tree)
    (ancestry : parent.info.path <+: child.info.path) : Source.childOrSelf parent child :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Write.child_or_self unique hp hc ancestry

/-- Realized ancestry supplies the first child on every strict descendant path. -/
theorem immediate_children {s : Sparse.State} (wf : Source.StateWF s)
    {b : Block} {tree : Sparse.Tree} (lookup : s.blocks b = some tree) (via : Tag) :
    ProtectedWrite.HasImmediateChildren (tree.map (·.info.path)) via :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Write.immediate_children wf lookup via

/-- The source writes zero through the owned protected tag and discards the
poison result. The actual sparse write exists by well-formedness and the
per-scalar heaplet facts. Its forward block relation composes with the
existing relation to the target. Source well-formedness and the initialized
runtime protector footprint survive the write. -/
theorem store_protected_zero {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc : Location} {via : Sparse.NumericTag}
    (related : StateRel scalarRel view owners target source) (wf : Source.StateWF source)
    (retag : ActivatedRetag source call tag loc) (owned : ProtectedScalar view owners source call tag loc)
    (numeric : tag.getLast? = some via) (body : Source.Expr) :
    ∃ source',
      Source.Steps PrefixHead 2 (.letE none (.write (.place ⟨loc, via, 1⟩) (.val [.integer 0])) body)
        source body source' ∧
      StateRel scalarRel view owners target source' ∧ Source.StateWF source' ∧
      ActivatedRetag source' call tag loc ∧ source'.heap = storeZero source.heap loc ∧
      (∀ b, b ≠ loc.1 → source'.blocks b = source.blocks b) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Write.store_protected_zero
    related wf retag owned numeric body

/-- From the literal post-call redexes, the source writes zero and both sides
free their local scalar cell. Publication derives its public byte from the
target's retained zero and the concrete source store. The conclusions supply
the state premises of `match_published_exit`, including its empty token and
the source's well-formedness and exact operational protector footprint. -/
theorem store_free_publish {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc localLoc : Location} {via localTag : Sparse.NumericTag}
    (related : StateRel scalarRel view owners target source) (wf : Source.StateWF source)
    (retag : ActivatedRetag source call tag loc) (owned : ProtectedScalar view owners source call tag loc)
    (numeric : tag.getLast? = some via) (cleanup : LocalCleanup target source loc localLoc localTag)
    (targetZero : target.heap loc = some (.integer 0)) (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    ∃ source' target',
      Source.Steps PrefixHead 4 (writeThenFree loc via localLoc localTag call) source (exit call) source' ∧
      Source.Steps PrefixHead 2 (freeThenExit localLoc localTag call) target (exit call) target' ∧
      StateRel scalarRel ((view.free localLoc).publish tag) (owners.emptyPayload call) target' source' ∧
      Published scalarRel (owners.emptyPayload call) target' source' call loc ∧
      Source.StateWF source' ∧ ActivatedRetag source' call tag loc :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.store_free_publish
    related wf retag owned numeric cleanup targetZero zeroRel

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

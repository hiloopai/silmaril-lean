module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.ListPath.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Adapter

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed

public section

theorem Carrier.read_wire {snapshot : Snapshot.Checked} {width group column : Nat}
    {leaf : LeafPlan Kind} {caps : ListPath.Chunk.Limits}
    {carrier : Carrier snapshot width group column leaf} {observation : carrier.Observation}
    (read : carrier.read caps = .ok observation) : carrier.Wire caps observation :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.read_wire read

theorem CheckedLeaf.wire {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : ListPath.Chunk.Limits}
    (leaf : CheckedLeaf compiled caps group) : leaf.bound.carrier.Wire caps leaf.observation :=
  Carrier.read_wire leaf.original

/-- The selected leaf retains the typed and raw original schema records. -/
theorem BoundLeaf.declaration {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group column : Nat}
    {compiled : Compiled limits snapshot} (bound : BoundLeaf compiled group column) :
    bound.leaf.column = column ∧
      ∃ entry : RecursiveSchema.Entry,
        snapshot.metadata.schema[bound.leaf.path.site.location.ordinal]? = some entry.1 ∧
        compiled.schema.items[bound.leaf.path.site.location.ordinal]? = some entry.2 ∧
        entry.1.physicalType = some bound.leaf.path.kind.physical :=
  ⟨(compiled.leaf_column bound.selected).1, compiled.leaf_original bound.selected⟩

/-- Binding a signed path into the existing scanner retains the full original
path, signed width, definition transitions and repetition thresholds. -/
theorem signed_levels {snapshot : Snapshot.Checked} {width group column : Nat}
    {leaf : LeafPlan Kind} {kind : RecursiveSchema.Kind} (original : SignedBinding snapshot width group column)
    (exact : original.leaf = signedPlan leaf kind) :
    original.plan.leaf = (leaf.path.site, kind) ∧ original.plan.steps {} = leaf.path.steps ∧
      original.plan.definitions = leaf.path.maxDefinition ∧ original.plan.repetitions = leaf.path.maxRepetition ∧
      ListPath.Chunk.wrappers original.plan = leaf.path.repeated.map (·.emptyLevel) := by
  have projected : original.plan = (signedPlan leaf kind).path.shape := original.projected.trans (congrArg (·.path.shape) exact)
  exact LeafPath.scan_levels projected

/-- The Boolean payload carrier uses the same ordered ancestors and levels
as the mixed declaration. -/
theorem boolean_levels (leaf : LeafPlan Kind) :
    (booleanPlan leaf).maxDefinition = leaf.path.maxDefinition ∧
      (booleanPlan leaf).maxRepetition = leaf.path.maxRepetition ∧
      (booleanPlan leaf).wrappers = leaf.path.repeated.map (·.emptyLevel) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.boolean_levels leaf

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed

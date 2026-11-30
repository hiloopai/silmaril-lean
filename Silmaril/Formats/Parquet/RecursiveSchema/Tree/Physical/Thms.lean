module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Dispatch

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical

public section

theorem Carrier.read_wire {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : LeafPlan Kind}
    {caps : Limits} {carrier : Carrier snapshot width group column leaf} {observation : carrier.Observation}
    (read : carrier.read caps = .ok observation) : carrier.Wire caps observation :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.read_wire read

/-- The constructor selects the original proof for this leaf's physical type. -/
theorem CheckedLeaf.wire {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : Limits}
    (leaf : CheckedLeaf compiled caps group) : leaf.bound.carrier.Wire caps leaf.observation :=
  Carrier.read_wire leaf.original

theorem BoundLeaf.declaration {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group column : Nat}
    {compiled : Compiled limits snapshot} (bound : BoundLeaf compiled group column) :
    bound.leaf.column = column ∧
      ∃ entry : RecursiveSchema.Entry,
        snapshot.metadata.schema[bound.leaf.path.site.location.ordinal]? = some entry.1 ∧
        compiled.schema.items[bound.leaf.path.site.location.ordinal]? = some entry.2 ∧
        entry.1.physicalType = some bound.leaf.path.kind.physical :=
  ⟨(compiled.leaf_column bound.selected).1, compiled.leaf_original bound.selected⟩

/-- The carrier is indexed by the same row group, positional column, full
footer path, physical kind and original native extent as the leaf read. -/
theorem BoundLeaf.original_column {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group column : Nat}
    {compiled : Compiled limits snapshot} (bound : BoundLeaf compiled group column) :
    ∃ rowGroup chunk span, snapshot.groupAt group = some rowGroup ∧ rowGroup.columns[column]? = some chunk ∧
      chunk.metadata.pathInSchema = bound.leaf.path.site.location.path ∧
      chunk.metadata.physicalType = bound.leaf.path.kind.physical ∧
      Page.columnSpan snapshot.footer.start chunk.metadata = some span :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.original_column bound.carrier

theorem GroupLeaves.column_at {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Limits} {group column : Nat}
    (result : GroupLeaves compiled caps group) (inside : column < compiled.leaves.size) :
    ∃ leaf, result.leaves[column]? = some leaf ∧ leaf.column = column :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.column_at result inside

theorem binary_levels (leaf : LeafPlan Kind) :
    (binaryPlan leaf).site = leaf.path.site ∧ (binaryPlan leaf).steps = leaf.path.steps ∧
    (binaryPlan leaf).maxDefinition = leaf.path.maxDefinition ∧
    (binaryPlan leaf).maxRepetition = leaf.path.maxRepetition ∧
    (binaryPlan leaf).wrappers = leaf.path.repeated.map (·.emptyLevel) :=
  ⟨rfl, rfl, Mixed.boolean_levels (mixedPlan leaf .boolean)⟩

/-- An observed BYTE_ARRAY page keeps the exact bytes and definition mask
in its original absolute value section. `PayloadWire.value_at` gives each
individual length prefix and octet slice. -/
theorem Carrier.byteArray_payload {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : LeafPlan Kind}
    {caps : Limits} {typed : leaf.path.kind = .byteArray}
    {original : ByteArray.CarrierFor snapshot (binaryPlan leaf) group column} {output : ByteArray.Observation}
    (wire : (Carrier.byteArray (width := width) typed original).Wire caps output)
    {page : Repeated.PlainLeaf.Chunk.ObservedPage Bytes} (member : page ∈ output.pages) :
    ByteArray.PayloadWire caps.binary (binaryPlan leaf) snapshot.bytes page.decoded :=
  ByteArray.WireFor.payload wire member

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical

module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical

open Silmaril.Formats Parquet RecursiveSchema.Tree Physical

private theorem from_mapError {α ε δ : Type} {first : Except ε α} {wrap : ε → δ} {out : α}
    (read : first.mapError wrap = .ok out) : first = .ok out := by
  cases first with
  | error => simp [Except.mapError] at read
  | ok => simpa only [Except.mapError, Except.ok.injEq] using read

public theorem read_wire {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : LeafPlan Kind}
    {caps : Limits} {carrier : Carrier snapshot width group column leaf} {observation : carrier.Observation}
    (read : carrier.read caps = .ok observation) : carrier.Wire caps observation := by
  cases carrier with
  | mixed _ original =>
    exact Mixed.Carrier.read_wire (from_mapError read)
  | byteArray _ original =>
    exact RecursiveSchema.ByteArray.readFor_wire (from_mapError read)

public theorem original_column {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : LeafPlan Kind}
    (carrier : Carrier snapshot width group column leaf) :
    ∃ rowGroup chunk span, snapshot.groupAt group = some rowGroup ∧ rowGroup.columns[column]? = some chunk ∧
      chunk.metadata.pathInSchema = leaf.path.site.location.path ∧
      chunk.metadata.physicalType = leaf.path.kind.physical ∧
      Page.columnSpan snapshot.footer.start chunk.metadata = some span := by
  cases carrier with
  | byteArray typed original =>
    exact ⟨_, _, _, original.groupAt, original.columnAt, original.path,
      by rw [typed]; exact original.physical, original.originalSpan⟩
  | mixed typed original =>
    cases original with
    | boolean booleanType original =>
      have kind : leaf.path.kind = .mixed .boolean := typed.trans (congrArg Kind.mixed booleanType)
      exact ⟨_, _, _, original.groupAt, original.columnAt, original.path,
        by rw [kind]; exact original.physical, original.originalSpan⟩
    | signed signedType original projected =>
      have kind := typed.trans (congrArg Kind.mixed signedType)
      exact ⟨_, _, _, original.groupAt, original.columnAt, by rw [original.path, projected]; rfl,
        by rw [kind, original.physical, projected]; rfl, original.originalSpan⟩

public theorem column_at {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Physical.Compiled limits snapshot} {caps : Limits} {group column : Nat}
    (result : GroupLeaves compiled caps group) (inside : column < compiled.leaves.size) :
    ∃ leaf, result.leaves[column]? = some leaf ∧ leaf.column = column := by
  have placed := congrArg (fun columns : List Nat => columns[column]?) result.ordered
  rw [List.getElem?_map, List.getElem?_range inside] at placed
  cases found : result.leaves[column]? with
  | none => simp [found] at placed
  | some leaf => exact ⟨leaf, rfl, by simpa [found] using placed⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical

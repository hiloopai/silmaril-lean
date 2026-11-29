module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.ListPath.Chunk.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.RecursiveSchema.Tree (LeafPlan LeafPath)
open Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed

private theorem from_mapError {α ε δ : Type} {first : Except ε α} {wrap : ε → δ} {out : α}
    (read : first.mapError wrap = .ok out) : first = .ok out := by
  cases first with
  | error => simp [Except.mapError] at read
  | ok => simpa only [Except.mapError, Except.ok.injEq] using read

public theorem read_wire {snapshot : Snapshot.Checked} {width group column : Nat}
    {leaf : LeafPlan Kind} {caps : RecursiveSchema.ListPath.Chunk.Limits}
    {carrier : Carrier snapshot width group column leaf} {observation : carrier.Observation}
    (read : carrier.read caps = .ok observation) : carrier.Wire caps observation := by
  cases carrier with
  | signed _ original _ =>
    exact (RecursiveSchema.ListPath.Chunk.readCarrier_wire (from_mapError read)).1
  | boolean _ original =>
    exact RecursiveSchema.Boolean.Chunk.read_wire (from_mapError read)

private theorem boolean_wrappers (leaf : LeafPlan Kind) :
    (booleanPlan leaf).wrappers = leaf.path.repeated.map (·.emptyLevel) := by
  simp only [booleanPlan, RecursiveSchema.Boolean.Plan.wrappers, RecursiveSchema.Repeated.PlainLeaf.Plan.wrappers,
    LeafPath.repeated, List.map_filterMap]
  congr 1
  funext pair
  obtain ⟨step, _⟩ := pair
  cases step <;> rfl

public theorem boolean_levels (leaf : LeafPlan Kind) :
    (booleanPlan leaf).maxDefinition = leaf.path.maxDefinition ∧
      (booleanPlan leaf).maxRepetition = leaf.path.maxRepetition ∧
      (booleanPlan leaf).wrappers = leaf.path.repeated.map (·.emptyLevel) := by
  have wrappers := boolean_wrappers leaf
  exact ⟨rfl, by simpa only [RecursiveSchema.Boolean.Plan.maxRepetition,
    RecursiveSchema.Repeated.PlainLeaf.Plan.maxRepetition, LeafPath.maxRepetition,
    List.length_map] using congrArg List.length wrappers, wrappers⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed

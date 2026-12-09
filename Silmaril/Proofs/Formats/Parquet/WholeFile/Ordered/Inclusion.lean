module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs
import Silmaril.Formats.Parquet.WholeFile.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Structure
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup
open Silmaril.Formats.Parquet.WholeFile

theorem bindColumn_flat {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection}
    {binding : FlatColumn.Binding snapshot selection}
    (bound : FlatColumn.bindColumn snapshot selection = .ok binding) :
    ∃ root leaves, snapshot.metadata.schema = root :: leaves ∧
      root.numChildren = some (leaves.length : Int) := by
  unfold FlatColumn.bindColumn at bound
  split at bound
  · rename_i root leaves shape
    refine ⟨root, leaves, shape, ?_⟩
    by_contra different
    have : (root.numChildren != some (leaves.length : Int)) = true := by simpa using different
    simp only [this] at bound
    exact absurd bound (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw])
  · simp at bound

theorem openFile_bindInt32 {int32 byteArray : Field} {limits : Limits} {source : Silmaril.Formats.Bytes}
    {checked : Checked int32 byteArray} (opened : openFile limits source int32 byteArray = .ok checked) :
    FlatColumn.bindColumn checked.snapshot ⟨int32.name, .int32, int32.layout⟩ = .ok checked.int32Binding := by
  unfold openFile at opened
  split at opened
  · simp at opened
  split at opened
  · simp at opened
  cases snapshot : (Snapshot.check limits.snapshot source).mapError Error.snapshot with
  | error _ => simp [snapshot, bind, Except.bind] at opened
  | ok snap =>
    cases left : (FlatColumn.bindColumn snap ⟨int32.name, .int32, int32.layout⟩).mapError (Error.bind .int32) with
    | error _ => simp [snapshot, left, bind, Except.bind] at opened
    | ok leftBinding =>
      cases right : (FlatColumn.bindColumn snap ⟨byteArray.name, .byteArray, byteArray.layout⟩).mapError
          (Error.bind .byteArray) with
      | error _ => simp [snapshot, left, right, bind, Except.bind] at opened
      | ok rightBinding =>
        simp [snapshot, left, right, bind, Except.bind, pure, Except.pure] at opened
        subst opened
        cases bound : FlatColumn.bindColumn snap ⟨int32.name, .int32, int32.layout⟩ with
        | error _ => simp [bound, Except.mapError] at left
        | ok b => simp [bound, Except.mapError] at left; simp [left]

/-- The two leaf columns of a fixed-profile group, as aligned columns. -/
def pairColumns (int32 byteArray : Field) (rows : List Row) :
    Scan.Columns (schema int32 byteArray) Value where
  rowCount := rows.length
  values := Fin.cases (motive := fun i => List (Option (Value ((schema int32 byteArray).kind i).2)))
    (rows.map Prod.fst) (fun _ => rows.map Prod.snd)
  length_eq := Fin.cases (List.length_map _) (fun _ => List.length_map _)

theorem pairColumns_toRows (int32 byteArray : Field) (rows : List Row) :
    (pairColumns int32 byteArray rows).toRows = rows.map (valueRow int32 byteArray) := by
  apply List.ext_getElem
  · simp [toRows_length, pairColumns]
  · intro row bound _
    funext i
    rw [toRows_cell]
    cases i using Fin.cases with
    | zero => simp only [pairColumns]; erw [List.getElem_map, List.getElem_map]; rfl
    | succ j => simp only [pairColumns]; erw [List.getElem_map, List.getElem_map]; rfl

/-- Every fixed-profile derivation is an ordered derivation of the same table. -/
noncomputable def ofFixed {limits : Limits} (derivation : WholeFile.Derivation limits) :
    Ordered.Derivation limits derivation.bytes
      ⟨schema derivation.int32 derivation.byteArray,
        derivation.groups.flatten.map (valueRow derivation.int32 derivation.byteArray)⟩ := by
  have flat := bindColumn_flat (openFile_bindInt32 derivation.opened)
  have length := derivation.allLeaves
  have bindings := derivation.orderedBindings
  refine
    { snapshot := derivation.checked.snapshot
      checked := derivation_snapshot
      root := flat.choose
      leaves := flat.choose_spec.choose
      shape := flat.choose_spec.choose_spec.1
      flat := flat.choose_spec.choose_spec.2
      coverage := ?_
      bindings := Fin.cases (motive := fun i => FlatColumn.Binding derivation.checked.snapshot
          (Ordered.selection ((schema derivation.int32 derivation.byteArray).kind i)))
        derivation.checked.int32Binding (fun _ => derivation.checked.byteArrayBinding)
      positions := ?_
      groups := derivation.groups.map (pairColumns derivation.int32 derivation.byteArray)
      groupCount := by rw [List.length_map, derivation.groupCount]
      groupWire := ?_
      rows := ?_ }
  · have shape := flat.choose_spec.choose_spec.1
    rw [shape, List.length_cons] at length
    show _ = 2
    omega
  · intro i
    cases i using Fin.cases with
    | zero => exact bindings.1
    | succ j =>
      have : j = 0 := Subsingleton.elim _ _
      subst this
      exact bindings.2
  · intro index bound
    rw [List.length_map] at bound
    obtain ⟨rows, found, group, integers, values, intWire, byteWire, _, _, _, rowCount, _, unzipped⟩ :=
      derivation.groupWire index (derivation.groupCount ▸ bound)
    have entry : derivation.groups[index] = rows := by
      rw [List.getElem?_eq_getElem bound] at found
      exact Option.some.inj found
    obtain ⟨_, _, _, _, located, _⟩ := id intWire
    refine ⟨group, located, ?_, ?_⟩
    · simp only [List.getElem_map, entry]
      exact rowCount
    · intro i
      have fst : rows.map Prod.fst = integers := by rw [← List.unzip_fst, unzipped]
      have snd : rows.map Prod.snd = values := by rw [← List.unzip_snd, unzipped]
      cases i using Fin.cases with
      | zero =>
        simp only [List.getElem_map, entry]
        show FlatColumn.ColumnWire _ _ _ _ _ (rows.map Prod.fst)
        rw [fst]
        exact intWire
      | succ j =>
        simp only [List.getElem_map, entry]
        show FlatColumn.ColumnWire _ _ _ _ _ (rows.map Prod.snd)
        rw [snd]
        exact byteWire
  · show derivation.groups.flatten.map _ = _
    rw [List.map_map, List.map_flatten]
    congr 1
    exact List.map_congr_left fun rows _ => (pairColumns_toRows _ _ rows).symm

/-- The fixed `[INT32, BYTE_ARRAY]` relation is included in the ordered relation. -/
theorem valid_le : WholeFile.valid ≤ Ordered.valid := by
  rintro bytes table ⟨limits, derivation, rfl, rfl⟩
  exact ⟨limits, ⟨ofFixed derivation⟩⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered

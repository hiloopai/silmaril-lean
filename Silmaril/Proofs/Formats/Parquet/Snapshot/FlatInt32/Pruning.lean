module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Defs
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import Silmaril.Formats.Parquet.Reader.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open Snapshot.FlatInt32 Snapshot.FlatInt32.Pruning
open Footer.Statistics.Int32 (Bounds)

variable {schema : Scan.Schema String Unit} {Failure : Type}

theorem test_false_of_contains (query : Query) (bounds : Bounds) (value : Int32)
    (within : bounds.Contains value) (excluded : query.excludes bounds = true) :
    query.comparison.test value query.value = false := by
  obtain ⟨lower, upper⟩ := within
  cases comparison : query.comparison <;>
    simp only [Query.excludes, comparison, decide_eq_true_eq] at excluded <;>
    simp only [Comparison.test, decide_eq_false_iff_not] <;> omega

theorem predicate_rejected (query : Query) (bounds : Bounds) (rows : Scan.Table schema Cell)
    (covers : query.Covers bounds rows) (excluded : query.excludes bounds = true) :
    ∀ row ∈ rows, (query.predicate schema row).getD false = false := by
  intro row mem
  unfold Query.predicate
  split
  · rename_i valid
    cases cell : row ⟨query.column, valid⟩ with
    | none => rfl
    | some value =>
      simp [test_false_of_contains query bounds value (covers row mem ⟨query.column, valid⟩ rfl value cell)
        excluded]
  · rfl

theorem scanPruned_equivalent (query : Query) (limits : Limits) (snapshot : Snapshot.Checked)
    (decode : Snapshot.DecodeGroup schema Cell Failure)
    (projection : (s : Scan.Schema String Unit) → Scan.Projection s)
    (sound : query.Sound (query.bounds limits snapshot) (snapshot.source decode)) :
    Events.EventStream.Equivalent (query.scanPruned limits snapshot decode projection)
      ((snapshot.readAll decode).scan projection query.predicate) := by
  apply Eq.symm
  apply Reader.scan_readAll_filterGroups (snapshot.source decode) (query.keep (query.bounds limits snapshot))
    projection query.predicate
  intro index mem skipped
  unfold Query.keep at skipped
  split at skipped
  · rename_i bound atIndex
    have excluded : query.excludes bound = true := by simpa using skipped
    obtain ⟨rows, decoded, covers⟩ := sound index mem bound atIndex excluded
    exact ⟨rows, decoded, predicate_rejected query bound rows covers excluded⟩
  · cases skipped

theorem readAllPruned_equivalent (query : Query) (limits : Limits) (schema : Scan.Schema String Unit)
    (bytes : Bytes) (projection : (s : Scan.Schema String Unit) → Scan.Projection s)
    (sound : query.InputSound limits schema bytes) :
    Events.EventStream.Equivalent (query.readAllPruned limits schema bytes projection)
      ((Snapshot.FlatInt32.readAll limits schema bytes).scan projection query.predicate) := by
  cases checked : Snapshot.check (Failure := Error Unit) limits.snapshot bytes with
  | error error =>
    simp [Query.readAllPruned, Snapshot.FlatInt32.readAll, Snapshot.readAll, Snapshot.openSource,
      checked, Events.EventStream.Equivalent]
    rfl
  | ok snapshot =>
    cases bound : bind (InputFailure := Unit) limits schema snapshot.metadata with
    | error error =>
      simp [Query.readAllPruned, Snapshot.FlatInt32.readAll, Snapshot.readAll, Snapshot.openSource,
        checked, bound, Events.EventStream.Equivalent]
      rfl
    | ok decode =>
      simpa [Query.readAllPruned, Snapshot.FlatInt32.readAll, Snapshot.readAll, Snapshot.openSource,
        Snapshot.Checked.readAll, checked, bound, Except.map] using
        scanPruned_equivalent query limits snapshot decode projection (sound snapshot decode checked bound)

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning

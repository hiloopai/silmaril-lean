module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Defs
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import Silmaril.Formats.Parquet.Reader.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open Snapshot.FlatInt32 (Cell)
open Snapshot.FlatInt32.Pruning Snapshot.FlatInt32.Pruning.Validation
open Footer.Statistics.Int32 (Bounds)

variable {schema : Scan.Schema String Unit} {limits : Validation.Limits} {bytes : Bytes}
  {column : Fin schema.width}

private theorem checkGroup_of_forM {ε α : Type} (check : α → Except ε Unit) (groups : List α)
    (verified : groups.forM check = .ok ()) (index : α) (mem : index ∈ groups) :
    check index = .ok () := by
  induction groups with
  | nil => simp at mem
  | cons head tail ih =>
    cases atHead : check head with
    | error error => simp [List.forM_cons, atHead, Bind.bind, Except.bind] at verified
    | ok result =>
      cases result
      simp [List.forM_cons, atHead, Bind.bind, Except.bind] at verified
      rcases List.mem_cons.mp mem with rfl | mem
      · exact atHead
      · exact ih verified mem

private theorem checkGroup_rows (source : Reader.Source Nat schema Cell ReadError)
    (column : Fin schema.width) (bounds : Array (Option Bounds)) (index : Nat) (bound : Bounds)
    (atIndex : bounds[index]? = some (some bound))
    (verified : checkGroup source column bounds index = .ok ()) :
    ∃ rows, source.readGroup index = .ok rows ∧
      rows.all (fun row => (row column).all (contains bound)) = true := by
  cases decoded : source.readGroup index with
  | error cause =>
    simp [checkGroup, atIndex, decoded, Except.mapError, Bind.bind, Except.bind] at verified
  | ok rows =>
    refine ⟨rows, rfl, ?_⟩
    by_cases contained : rows.all (fun row => (row column).all (contains bound)) = true
    · exact contained
    · simp only [checkGroup, atIndex, decoded, Except.mapError, Bind.bind, Except.bind,
        contained] at verified
      cases verified

theorem inputSound (checked : Checked limits schema bytes column)
    (comparison : Comparison) (value : Int32) :
    (Query.mk column.val comparison value).InputSound limits.reader schema bytes := by
  intro snapshot decode opened bound
  rw [checked.opened] at opened
  cases opened
  rw [checked.bound] at bound
  cases bound
  intro index mem bound atIndex _
  rw [Query.bounds, checked.readBounds] at atIndex
  obtain ⟨rows, decoded, all⟩ := checkGroup_rows _ _ _ _ _ atIndex
    (checkGroup_of_forM _ _ checked.verified index mem)
  refine ⟨rows, decoded, ?_⟩
  intro row mem i same cell present
  have eq : i = column := Fin.ext same
  subst i
  have within := List.all_eq_true.mp all row mem
  simpa [present, contains] using within

private theorem denoteGroups_eof (readGroup : Nat → Except ReadError (Reader.RowGroup schema Cell))
    (groups : List Nat) (reads : ∀ index ∈ groups, ∃ rows, readGroup index = .ok rows) :
    (Reader.denoteGroups readGroup groups).2 = .eos := by
  induction groups with
  | nil => rfl
  | cons index rest ih =>
    obtain ⟨rows, head⟩ := reads index (by simp)
    have tail := ih (fun next mem => reads next (List.mem_cons_of_mem _ mem))
    simp [Reader.denoteGroups, head, tail]

theorem checkEOF_sound (checked : Checked limits schema bytes column) (exhausted : checked.checkEOF = true) :
    ((Snapshot.readAll limits.reader.snapshot
      (Snapshot.FlatInt32.bind (InputFailure := Unit) limits.reader schema) bytes).collect.map
        Events.Observation.termination) = .ok .eos := by
  let source := checked.snapshot.source checked.decode
  have reads : ∀ index ∈ source.groups, ∃ rows, source.readGroup index = .ok rows := by
    intro index mem
    unfold Checked.checkEOF at exhausted
    have atIndex := List.all_eq_true.mp exhausted index mem
    split at atIndex
    · rename_i bound located
      obtain ⟨rows, decoded, _⟩ := checkGroup_rows _ _ _ _ _ located
        (checkGroup_of_forM _ _ checked.verified index mem)
      exact ⟨rows, decoded⟩
    · cases decoded : source.readGroup index with
      | ok rows => exact ⟨rows, rfl⟩
      | error reason => simp [source, decoded] at atIndex
  have eof := denoteGroups_eof source.readGroup source.groups reads
  dsimp only [source] at eof
  simp [Snapshot.readAll, Snapshot.openSource, checked.opened, checked.bound, Except.map,
    Reader.collect_readAll, Reader.denote, eof]

theorem prunedSource_spec (checked : Checked limits schema bytes column)
    (comparison : Comparison) (value : Int32) :
    ∃ snapshot decode,
      Snapshot.check (Failure := Snapshot.FlatInt32.Error Unit) limits.reader.snapshot bytes = .ok snapshot ∧
      Snapshot.FlatInt32.bind limits.reader schema snapshot.metadata = .ok decode ∧
      checked.prunedSource comparison value =
        (Query.mk column.val comparison value).pruneSource limits.reader snapshot decode := by
  refine ⟨checked.snapshot, checked.decode, checked.opened, checked.bound, ?_⟩
  simp [Checked.prunedSource, Query.pruneSource, Query.bounds, checked.readBounds]

theorem scan_equivalent (checked : Checked limits schema bytes column)
    (comparison : Comparison) (value : Int32)
    (projection : (s : Scan.Schema String Unit) → Scan.Projection s) :
    Events.EventStream.Equivalent (checked.scan comparison value projection)
      ((Snapshot.FlatInt32.readAll limits.reader schema bytes).scan projection
        (Query.mk column.val comparison value).predicate) := by
  have law := (Query.mk column.val comparison value).readAllPruned_equivalent
    limits.reader schema bytes projection (inputSound checked comparison value)
  simpa [Checked.scan, Checked.prunedSource, Query.readAllPruned, checked.opened, checked.bound, Query.scanPruned,
    Query.pruneSource, Query.bounds, checked.readBounds] using law

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation

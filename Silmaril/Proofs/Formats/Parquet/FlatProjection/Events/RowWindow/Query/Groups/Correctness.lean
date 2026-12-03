module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Defs
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups

open Silmaril.Formats Silmaril.Relational
open Parquet.FlatProjection.Events.RowWindow.Query (Pair Selection Request)
open Parquet.FlatProjection.Events.RowWindow.Query.Groups
open Parquet.FlatProjection.Events.RowWindow.Query.Groups.Internal
open Parquet.FlatProjection.Events.Logical
open Parquet.FlatColumn.Window
open Parquet.Snapshot.FlatInt32.Pruning (Comparison Query)

theorem prepare_snapshot {limits : Limits} {source : Bytes} {numberOrdinal textOrdinal : Nat}
    {prepared : Prepared limits} (admitted : prepare limits source numberOrdinal textOrdinal = .ok prepared) :
    prepared.pair.snapshot.bytes = source ∧ prepared.pair.number.columnOrdinal = numberOrdinal ∧
      prepared.pair.text.columnOrdinal = textOrdinal := by
  unfold prepare at admitted
  split at admitted
  · cases admitted
  cases opened : Pair.openFile limits.group.reader source numberOrdinal textOrdinal with
  | error cause => simp [opened, Except.mapError, Bind.bind, Except.bind] at admitted
  | ok pair =>
    simp only [opened, Except.mapError, Bind.bind, Except.bind] at admitted
    split at admitted
    · cases admitted
    cases groups : prepareGroups limits.group pair pair.native.indices with
    | error cause => simp [groups] at admitted
    | ok entries =>
      rcases entries with ⟨entries, ordered⟩
      simp only [groups, Pure.pure, Except.pure] at admitted
      cases admitted
      exact Pair.openFile_exact opened

variable {groupLimits : Parquet.FlatProjection.Events.RowWindow.Query.Limits}
variable {pair : Pair} {comparison : Comparison} {value : Int32} {selection : Selection}

private theorem schedule_exact {budget : Selective.Limits} {groups : List (Group groupLimits pair)}
    {planned : List (Scheduled groupLimits pair comparison value selection)}
    (ran : schedule comparison value selection budget groups = .ok planned) :
    planned.map (fun item => item.group.1) = groups.map Sigma.fst ∧
      (planned.map Scheduled.work).sum ≤ budget.maxWork ∧
      (planned.map Scheduled.windows).sum ≤ budget.maxWindows := by
  induction groups generalizing budget planned with
  | nil =>
    have empty : planned = [] := (Except.ok.inj ran).symm
    subst planned
    simp
  | cons group rest ih =>
    by_cases zero : budget.maxWork = 0
    · simp [schedule, zero, Bind.bind, Except.bind] at ran
    let localBudget := { budget with maxWork := budget.maxWork - 1 }
    cases plan : group.2.val.plan localBudget comparison value selection with
    | error cause =>
      simp [schedule, zero, localBudget, plan, Except.mapError, Bind.bind, Except.bind] at ran
    | ok request =>
      let remaining : Selective.Limits :=
        ⟨budget.maxWindows - request.windows.length, localBudget.maxWork - request.work⟩
      cases tail : schedule comparison value selection remaining rest with
      | error cause =>
        have plan' : group.2.val.plan { budget with maxWork := budget.maxWork - 1 }
            comparison value selection = .ok request := plan
        have tail' : schedule comparison value selection
            ⟨budget.maxWindows - request.windows.length, budget.maxWork - 1 - request.work⟩ rest =
            .error cause := tail
        simp [schedule, zero, Except.mapError, Bind.bind, Except.bind, plan', tail'] at ran
      | ok schedules =>
        have plan' : group.2.val.plan { budget with maxWork := budget.maxWork - 1 }
            comparison value selection = .ok request := plan
        have tail' : schedule comparison value selection
            ⟨budget.maxWindows - request.windows.length, budget.maxWork - 1 - request.work⟩ rest =
            .ok schedules := tail
        simp only [schedule, zero, ite_false, Except.mapError, Bind.bind, Except.bind,
          plan', tail', Pure.pure, Except.pure] at ran
        cases ran
        obtain ⟨ordinals, work, windows⟩ := ih tail
        have withinWork : request.work ≤ budget.maxWork - 1 := request.work_le
        have withinWindows : request.windows.length ≤ budget.maxWindows := request.windows_le
        change (schedules.map Scheduled.work).sum ≤ budget.maxWork - 1 - request.work at work
        change (schedules.map Scheduled.windows).sum ≤ budget.maxWindows - request.windows.length at windows
        simp only [List.map_cons, ordinals, List.sum_cons, Scheduled.work, Scheduled.windows]
        exact ⟨True.intro, by omega, by omega⟩

private def scan (pair : Pair) (query : Query) (selection : Selection) (batches : List pair.Batch) :
    Stream Unit :=
  scanInt32 (pair.normalize batches) query selection

private def scanRows (pair : Pair) (query : Query) (selection : Selection) (batches : List pair.Batch) :
    Scan.Table (selection pair.logical.schema).schema Arrow.Dictionary.Stream.Mixed.Values.Events.Cell :=
  (selection pair.logical.schema).project
    (Scan.select (int32Predicate query pair.logical.schema)
      ((batches.flatMap (·.toRows)).map pair.logical.row))

private theorem collect_scan (pair : Pair) (query : Query) (selection : Selection) (batches : List pair.Batch) :
    (scan pair query selection batches).collect =
      .ok ⟨⟨(selection pair.logical.schema).schema, scanRows pair query selection batches⟩, .eos⟩ := by
  rw [scan, collect_scanInt32, pair.normalize_collect]
  rfl

private theorem scanRows_append (pair : Pair) (query : Query) (selection : Selection)
    (head tail : List pair.Batch) :
    scanRows pair query selection (head ++ tail) =
      scanRows pair query selection head ++ scanRows pair query selection tail := by
  simp [scanRows, Scan.Projection.project, Scan.select, List.flatMap_append, List.filter_append]

private theorem equivalent_append (pair : Pair) (query : Query) (selection : Selection)
    {a b c d : List pair.Batch}
    (head : Arrow.Events.EventStream.Equivalent (scan pair query selection a) (scan pair query selection b))
    (tail : Arrow.Events.EventStream.Equivalent (scan pair query selection c) (scan pair query selection d)) :
    Arrow.Events.EventStream.Equivalent (scan pair query selection (a ++ c))
      (scan pair query selection (b ++ d)) := by
  unfold Arrow.Events.EventStream.Equivalent at head tail ⊢
  simp only [collect_scan, Except.ok.injEq, Arrow.Events.Observation.mk.injEq,
    Scan.Observation.mk.injEq, heq_iff_eq, true_and, and_true] at head tail ⊢
  rw [scanRows_append, scanRows_append, head, tail]

private theorem execute_exact (scheduled : Scheduled groupLimits pair comparison value selection)
    {completed : Completed pair} (ran : scheduled.execute = .ok completed) :
    ∃ batch : pair.Batch,
      pair.native.readGroup groupLimits.reader scheduled.group.1 = .ok batch ∧
      completed.visit.ordinal = scheduled.group.1 ∧
      completed.visit.windows.length = scheduled.windows ∧
      Arrow.Events.EventStream.Equivalent (scan pair ⟨0, comparison, value⟩ selection completed.batches)
        (scan pair ⟨0, comparison, value⟩ selection [batch]) := by
  rcases scheduled with ⟨⟨ordinal, prepared, same⟩, budget, request⟩
  subst pair
  cases execution : prepared.execute request with
  | error cause => simp [Scheduled.execute, execution, Except.mapError, Bind.bind, Except.bind] at ran
  | ok output =>
    simp only [Scheduled.execute, execution, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at ran
    cases ran
    obtain ⟨batch, full⟩ := prepared.full_read
    refine ⟨batch, full, rfl, rfl, ?_⟩
    have ref : prepared.reference comparison value selection =
        scan prepared.pair ⟨0, comparison, value⟩ selection [batch] := by
      simp [Parquet.FlatProjection.Events.RowWindow.Query.Prepared.reference,
        Parquet.FlatProjection.Events.RowWindow.Query.Pair.normalize,
        Parquet.FlatProjection.Events.Checked.traceGroups, full, scan]
    rw [← ref]
    exact prepared.execute_equivalent execution

private theorem execute_all {planned : List (Scheduled groupLimits pair comparison value selection)}
    {completed : List (Completed pair)}
    (ran : planned.mapM Scheduled.execute = .ok completed) :
    ∃ batches : List pair.Batch,
      pair.native.traceGroups groupLimits.reader (planned.map fun item => item.group.1) = ⟨batches, .eos⟩ ∧
      completed.map (fun entry => entry.visit.ordinal) = planned.map (fun item => item.group.1) ∧
      (completed.map (fun entry => entry.visit.windows.length)).sum = (planned.map Scheduled.windows).sum ∧
      Arrow.Events.EventStream.Equivalent (scan pair ⟨0, comparison, value⟩ selection
        (completed.flatMap Completed.batches)) (scan pair ⟨0, comparison, value⟩ selection batches) := by
  induction planned generalizing completed with
  | nil =>
    have empty : completed = [] := by simpa [Pure.pure, Except.pure] using ran.symm
    subst completed
    exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons scheduled rest ih =>
    cases first : scheduled.execute with
    | error cause => simp [List.mapM_cons, first, Bind.bind, Except.bind] at ran
    | ok entry =>
      cases later : rest.mapM Scheduled.execute with
      | error cause => simp [List.mapM_cons, first, later, Bind.bind, Except.bind] at ran
      | ok tail =>
        simp only [List.mapM_cons, first, later, Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
        cases ran
        obtain ⟨batch, full, ordinal, firstWindows, headEq⟩ := execute_exact scheduled first
        obtain ⟨batches, read, ordinals, laterWindows, tailEq⟩ := ih later
        refine ⟨batch :: batches, ?_, ?_, ?_, ?_⟩
        · simp [Parquet.FlatProjection.Events.Checked.traceGroups, full, read]
        · simp [ordinal, ordinals]
        · simp [firstWindows, laterWindows]
        · exact equivalent_append pair ⟨0, comparison, value⟩ selection headEq tailEq

variable {limits : Limits}

theorem run_equivalent (prepared : Prepared limits) {budget : Selective.Limits}
    {comparison : Comparison} {value : Int32} {selection : Selection} {result : Result}
    (ran : prepared.run budget comparison value selection = .ok result) :
    Arrow.Events.EventStream.Equivalent result.stream (prepared.reference comparison value selection) ∧
      result.groups.map Visit.ordinal = prepared.pair.native.indices ∧
      result.work ≤ budget.maxWork ∧ result.windows ≤ budget.maxWindows ∧
      result.windows = (result.groups.map fun entry => entry.windows.length).sum := by
  let width := (selection prepared.pair.logical.schema).width
  by_cases widthCap : limits.group.reader.primitive.maxFields < width
  · simp [Prepared.run, width, widthCap, Bind.bind, Except.bind] at ran
  by_cases workCap : budget.maxWork < 1 + width
  · simp [Prepared.run, width, widthCap, workCap, Bind.bind, Except.bind] at ran
  let remaining := { budget with maxWork := budget.maxWork - (1 + width) }
  cases plan : schedule comparison value selection remaining prepared.groups with
  | error cause => simp [Prepared.run, width, widthCap, workCap, remaining, plan, Bind.bind, Except.bind] at ran
  | ok planned =>
    have scheduled : schedule comparison value selection
        { budget with maxWork := budget.maxWork - (1 + (selection prepared.pair.logical.schema).width) }
        prepared.groups = .ok planned := plan
    simp only [Prepared.run, width, widthCap, workCap, ite_false, scheduled, Bind.bind, Except.bind] at ran
    cases execute : planned.mapM Scheduled.execute with
    | error cause => simp [execute] at ran
    | ok completed =>
      simp only [execute, Pure.pure, Except.pure] at ran
      cases ran
      obtain ⟨ordinals, work, windows⟩ := schedule_exact plan
      obtain ⟨full, trace, visits, visitWindows, equivalent⟩ := execute_all execute
      have ordered := ordinals.trans prepared.ordered
      rw [ordered] at trace
      refine ⟨?_, ?_, ?_, windows, ?_⟩
      · simpa [Prepared.reference, Parquet.FlatProjection.Events.Checked.trace, trace,
          Parquet.FlatProjection.Events.RowWindow.Query.Pair.normalize, scan] using equivalent
      · simpa only [List.map_map, Function.comp_def] using visits.trans ordered
      · change (planned.map Scheduled.work).sum ≤ budget.maxWork - (1 + width) at work
        change 1 + width + (planned.map Scheduled.work).sum ≤ budget.maxWork
        omega
      · simpa only [List.map_map, Function.comp_def] using visitWindows.symm

private theorem admitted_trace (groups : List (Group groupLimits pair)) :
    ∃ batches : List pair.Batch,
      pair.native.traceGroups groupLimits.reader (groups.map Sigma.fst) = ⟨batches, .eos⟩ := by
  induction groups with
  | nil => exact ⟨[], rfl⟩
  | cons group rest ih =>
    rcases group with ⟨ordinal, prepared, same⟩
    subst pair
    obtain ⟨batch, read⟩ := prepared.full_read
    obtain ⟨batches, readRest⟩ := ih
    exact ⟨batch :: batches, by simp [Parquet.FlatProjection.Events.Checked.traceGroups, read, readRest]⟩

theorem full_trace (prepared : Prepared limits) :
    ∃ batches : List prepared.pair.Batch,
      prepared.pair.native.trace limits.group.reader = ⟨batches, .eos⟩ := by
  obtain ⟨batches, read⟩ := admitted_trace prepared.groups
  rw [prepared.ordered] at read
  exact ⟨batches, read⟩

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups

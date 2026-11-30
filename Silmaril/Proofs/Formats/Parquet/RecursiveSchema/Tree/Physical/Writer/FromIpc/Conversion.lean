module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Thms
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.Defs

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc

open Silmaril.Formats
open Silmaril.Relational
open Arrow.RecursiveSchema hiding Limits
open Arrow.RecursiveSchema.Stream.Events
  (declarations declarations_signature fieldName projectObservation projectTrace terminal)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (selected_names)
open Parquet.RecursiveSchema.Tree.Physical
open Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc

public theorem parquetCells_eq (row : Binary.Rows.Row) (reversed : Rows.Row) :
    parquetCells row reversed = reversed.reverse ++ row.map (Option.map parquetValue) := by
  induction row generalizing reversed with
  | nil => simp [parquetCells]
  | cons cell rest ih => cases cell <;> simp [parquetCells, ih, List.append_assoc]

private theorem projectGroups_eq {source : Signature} (projection : Scan.Projection source)
    (groups : List Binary.Rows.Observation) :
    projectGroups projection groups = groups.map (projectObservation projection) := by
  unfold projectGroups
  apply List.map_congr_left
  intro batch _
  simp only [projectObservation, List.map_ofFn, Function.comp_def, List.getElem?_toArray]
  rfl

open Parquet.RecursiveSchema.Tree.Writer (checkFile buildFor require)

private theorem emitProjected_eq (limits : Writer.Limits) {source : Signature}
    (projection : Scan.Projection source) (groups : List Binary.Rows.Observation) (checksum : Bool) :
    emitProjected limits projection groups checksum =
      Writer.emit limits ⟨Arrow.RecursiveSchema.Stream.Events.ToIpc.schemaOfFor projection.schema,
        (projectGroups projection groups).map parquetObservation, checksum⟩ := by
  unfold emitProjected
  cases early : checkFile (E := Rows.Error) limits.tree groups with
  | ok => rfl
  | error cause =>
    let projected := (projectGroups projection groups).map parquetObservation
    have length : projected.length = groups.length := by simp [projected, projectGroups_eq]
    have counts : (projected.map (·.rowCount)).sum = (groups.map (·.rowCount)).sum := by
      simp [projected, projectGroups_eq, List.map_map, Function.comp_def, parquetObservation, projectObservation]
    have late : checkFile (E := Rows.Error) limits.tree
        projected = .error cause := by
      by_cases groupCap : groups.length ≤ Parquet.RecursiveSchema.ListPath.Writer.groupBudget limits.tree.toLimits
      · by_cases rowCap : (groups.map (·.rowCount)).sum < 2^63 ∧
            (groups.map (·.rowCount)).sum ≤ limits.tree.maxTotalRows
        · simp only [checkFile, require, dite_eq_left groupCap, dite_eq_left rowCap] at early
          cases early
        · simp only [checkFile, require, length, counts, dite_eq_left groupCap, dite_eq_right rowCap] at early ⊢
          change Except.error (.totalRowLimit (groups.map (·.rowCount)).sum) = .error cause at early ⊢
          exact congrArg Except.error (Except.error.inj early)
      · simp only [checkFile, require, length, dite_eq_right groupCap] at early ⊢
        change Except.error (.groupLimit groups.length) = .error cause at early ⊢
        exact congrArg Except.error (Except.error.inj early)
    change .error cause = Writer.emit limits ⟨_, projected, checksum⟩
    simp only [Parquet.RecursiveSchema.Tree.Physical.Writer.emit, Writer.emitChecked, Writer.build, buildFor, late]
    rfl

public theorem convert_eq (limits : Writer.FromIpc.Limits) (input : KBytes) (checksum : Bool)
    (selection : Selection) :
    convert limits input checksum selection =
      match Binary.Stream.Events.readProjected limits.ipc input selection with
      | .error cause => .error (.openError cause)
      | .ok events =>
        match events.2.termination with
        | .eos => (Writer.emit limits.parquet (writerInput events checksum)).mapError .writer
        | .readError cause => .error (.terminal cause (events.2.batches.map Binary.Stream.Events.eraseBatch))
        | .closeError cause => .error (.closeError cause (events.2.batches.map Binary.Stream.Events.eraseBatch))
        | .closed => .error (.closed (events.2.batches.map Binary.Stream.Events.eraseBatch)) := by
  cases original : Binary.Stream.readTrace limits.ipc input with
  | error cause =>
    simp [convert, original, Binary.Stream.Events.readProjected_open_error selection original]
  | ok source =>
    let projection := selection (Binary.Stream.Events.unprojected source)
    let events : SourceEvents := ⟨projection.schema,
      projectTrace projection (Binary.Stream.Events.ofTrace source (Binary.Stream.readTrace_wire original))⟩
    have accepted : Binary.Stream.Events.readProjected limits.ipc input selection = .ok events := by
      unfold Binary.Stream.Events.readProjected Arrow.RecursiveSchema.Stream.Events.project Binary.Stream.Events.read
      split
      · rename_i cause failed
        rw [original] at failed
        contradiction
      · rename_i trace opened
        have same : trace = source := Except.ok.inj (opened.symm.trans original)
        subst trace
        rfl
    obtain ⟨checked, _, opened, _, observations, ending⟩ :=
      (Binary.Stream.Events.readProjected_wire accepted).original
    have same : checked = source := Except.ok.inj (opened.symm.trans original)
    subst checked
    have groups : projectGroups (selection (Binary.Stream.Events.unprojected source))
        (source.batches.map (·.observed)) =
        events.2.batches.map Binary.Stream.Events.eraseBatch := by
      simpa only [projectGroups_eq, List.map_map, Function.comp_def] using observations.symm
    cases reached : source.terminal <;>
      simp only [convert, original, reached, accepted, ending, terminal, emitProjected_eq,
        groups, writerInput, List.map_map, Function.comp_def]; rfl

public theorem writer_result {limits : Writer.FromIpc.Limits} {input : KBytes} {checksum : Bool}
    {selection : Selection}
    {result : Except Parquet.RecursiveSchema.Tree.Physical.Writer.Error Writer.Output}
    (converted : convert limits input checksum selection = result.mapError Error.writer) :
    ∃ events, Binary.Stream.Events.readProjected limits.ipc input selection = .ok events ∧
      Binary.Stream.Events.ReadWire limits.ipc input selection events ∧ events.2.termination = .eos ∧
      Writer.emit limits.parquet (writerInput events checksum) = result := by
  rw [convert_eq] at converted
  cases source : Binary.Stream.Events.readProjected limits.ipc input selection with
  | error cause => cases result <;> simp [source, Except.mapError] at converted
  | ok events =>
    cases ending : events.2.termination with
    | eos =>
      refine ⟨events, rfl, Binary.Stream.Events.readProjected_wire source, ending, ?_⟩
      cases target : Writer.emit limits.parquet (writerInput events checksum) <;>
        cases result <;> simp_all [Except.mapError]
    | _ => cases result <;> simp [source, ending, Except.mapError] at converted

public theorem convert_events {limits : Writer.FromIpc.Limits} {input : KBytes} {checksum : Bool}
    {selection : Selection} {output : Writer.Output}
    (written : convert limits input checksum selection = .ok output) :
    ∃ source target, Binary.Stream.Events.readProjected limits.ipc input selection = .ok source ∧
      Binary.Stream.Events.ReadWire limits.ipc input selection source ∧ source.2.termination = .eos ∧
      Rows.Events.read limits.parquet.tree.schema.snapshot limits.parquet.reader output.bytes = .ok target ∧
      declarations target.1 = declarations source.1 ∧
      target.2.batches.map (Writer.observation ∘ Rows.Events.eraseBatch) =
        source.2.batches.map (parquetObservation ∘ Binary.Stream.Events.eraseBatch) ∧
      target.2.termination = .eos := by
  obtain ⟨source, accepted, wire, ended, emitted⟩ := writer_result (result := .ok output) written
  obtain ⟨_, _, reopened⟩ := Writer.emit_wire emitted
  obtain ⟨target, read, declared, batches, eos⟩ := reopened.events
  obtain ⟨original, _, _, selected, _, _⟩ := wire.original
  have names : declarations source.1 = (writerInput source checksum).schema.fields.map
      (fun field => (fieldName field, field)) := by
    rw [selected]
    exact selected_names (selection (Binary.Stream.Events.unprojected original))
      (declarations_signature original.schema.fields) rfl
  exact ⟨source, target, accepted, wire, ended, read, declared.trans names.symm, batches, eos⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc

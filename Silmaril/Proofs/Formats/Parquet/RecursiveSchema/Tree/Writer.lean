module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Writer

open Silmaril.Formats
open Parquet Parquet.RecursiveSchema.Tree
open Parquet.RecursiveSchema.Tree.Writer
open Arrow.RecursiveSchema.Batch.Rows (Observation)

public theorem emit_wire {limits : Limits} {input : Input} {out : Output}
    (written : emit limits input = .ok out) :
    ∃ groups, Construction limits input out groups ∧ Readback limits input out groups := by
  unfold emit at written
  cases emitted : emitChecked limits input with
  | error cause => simp [emitted, Except.map] at written
  | ok checked =>
    simp [emitted, Except.map] at written
    subst out
    exact ⟨checked.groups, checked.construction, checked.readback⟩

public theorem group_at {K Payload E Value : Type} {R : Nat → Type} {read : (ordinal : Nat) → Except E (R ordinal)}
    {observe : {ordinal : Nat} → R ordinal → Observation Value} {traces : {ordinal : Nat} → R ordinal → Rows.Projection.Traces Payload}
    {ordinal : Nat} {inputs : List (Observation Value)} {groups : List (WrittenGroup K Payload)}
    (wire : GroupsReadbackFor read observe traces ordinal inputs groups)
    {index : Nat} {input : Observation Value} (found : inputs[index]? = some input) :
    ∃ group, groups[index]? = some group ∧ GroupReadbackFor read observe traces (ordinal + index) input group := by
  induction wire generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      simp at found
      subst input
      exact ⟨_, rfl, by simpa using head⟩
    | succ index =>
      obtain ⟨group, written, read⟩ := ih (by simpa only [List.getElem?_cons_succ] using found)
      exact ⟨group, written, by simpa only [Nat.add_assoc, Nat.add_comm 1 index] using read⟩

public theorem read_groups {K Payload E Value : Type} {R : Nat → Type}
    {read : (ordinal : Nat) → Except E (R ordinal)}
    {observe : {ordinal : Nat} → R ordinal → Observation Value}
    {traces : {ordinal : Nat} → R ordinal → Rows.Projection.Traces Payload}
    {start : Nat} {inputs : List (Observation Value)} {groups : List (WrittenGroup K Payload)}
    (wire : GroupsReadbackFor read observe traces start inputs groups) :
    (List.range' start inputs.length).mapM (fun ordinal => (read ordinal).map observe) = .ok inputs := by
  induction wire with
  | nil => rfl
  | cons head _ next =>
    obtain ⟨_, read, same, _⟩ := head
    rw [List.length_cons, List.range'_succ, List.mapM_cons, next]
    simp [read, Except.map, same, bind, Except.bind, pure, Except.pure]

public theorem group_original {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Limits} {compiled : Compiled schemaLimits snapshot}
    {ordinal : Nat} {input : Observation} {group : WrittenGroup}
    (wire : GroupReadback limits compiled ordinal input group) :
    ∃ result, Rows.readGroupChecked compiled limits.reader ordinal = .ok result ∧
      result.observation = input ∧
      (result.inputs.map fun column => column.original.atoms).toArray = group.traces ∧
      result.inputs.map Rows.CheckedColumn.ordinal = List.range compiled.leaves.size := by
  obtain ⟨result, read, rows, atoms⟩ := wire
  refine ⟨result, read, rows, ?_, Rows.GroupResult.order read⟩
  simpa [Rows.tapes, Function.comp_def, Rows.CheckedColumn.tape, Rows.tape_atoms] using atoms

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Writer

module

public import Silmaril.Formats.Arrow.Writer.Rows.Defs
import all Silmaril.Formats.Arrow.Writer.Rows.Defs

public section

namespace Silmaril.Formats.Arrow.Writer

private theorem mapM_recover {α β : Type} (decode : α → Except Error β) (encode : β → α)
    (recover : ∀ a b, decode a = .ok b → encode b = a)
    {input : List α} {output : List β} (admitted : input.mapM decode = .ok output) :
    output.map encode = input := by
  induction input generalizing output with
  | nil => cases admitted; rfl
  | cons first rest ih =>
    rw [List.mapM_cons] at admitted
    cases head : decode first with
    | error cause => simp [head, Bind.bind, Except.bind] at admitted
    | ok value =>
      cases tail : rest.mapM decode with
      | error cause => simp [head, tail, Bind.bind, Except.bind] at admitted
      | ok values =>
        simp [head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at admitted
        subst output
        simp [recover first value head, ih tail]

private theorem observe_slots {α : Type} (unpack : Value → Except Error α) (pack : α → Value)
    (recover : ∀ cell value, unpack cell = .ok value → pack value = cell)
    {slots : Column} {values : List (Option α)}
    (admitted : slots.mapM (Option.mapM unpack) = .ok values) :
    values.map (Option.map pack) = slots := by
  refine mapM_recover _ _ (fun cell result decoded => ?_) admitted
  cases cell with
  | none => cases decoded; rfl
  | some cell =>
    cases h : unpack cell with
    | error cause => simp [Option.mapM, h, Functor.map, Except.map] at decoded
    | ok value =>
      simp [Option.mapM, h, Functor.map, Except.map] at decoded
      subst result
      simp [recover cell value h]

private theorem int32Cell_exact (cell : Value) (n : Int32) (read : int32Cell cell = .ok n) :
    .int32 n = cell := by
  cases cell <;> simp_all [int32Cell]

private theorem utf8Cell_exact (cell : Value) (text : String) (read : utf8Cell cell = .ok text) :
    .utf8 text = cell := by
  cases cell <;> simp_all [utf8Cell]

private theorem packColumn_exact {field : Field} {slots : Column} {column : NamedColumn}
    (written : packColumn field slots = .ok column) :
    column.field = field ∧ column.values.observe = slots := by
  obtain ⟨name, nullable, kind⟩ := field
  cases kind with
  | int32 =>
    cases chosen : slots.mapM (Option.mapM int32Cell) with
    | error cause => simp [packColumn, chosen, Except.map] at written
    | ok values =>
      simp [packColumn, chosen, Except.map] at written
      subst column
      exact ⟨rfl, observe_slots int32Cell Value.int32 int32Cell_exact chosen⟩
  | utf8 =>
    cases chosen : slots.mapM (Option.mapM utf8Cell) with
    | error cause => simp [packColumn, chosen, Except.map] at written
    | ok values =>
      simp [packColumn, chosen, Except.map] at written
      subst column
      exact ⟨rfl, observe_slots utf8Cell Value.utf8 utf8Cell_exact chosen⟩

private theorem splitRow_exact {rows : List Row} {parts : List (Option Value × Row)}
    (split : rows.mapM splitRow = .ok parts) :
    parts.map (fun part => part.1 :: part.2) = rows := by
  refine mapM_recover _ _ (fun row part decoded => ?_) split
  cases row with
  | nil => cases decoded
  | cons first rest => cases decoded; rfl

private theorem emptyRows {rows : List Row} (all : rows.all List.isEmpty = true) :
    List.replicate rows.length [] = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases row <;> simp_all [List.replicate_succ]

private theorem zipParts (parts : List (Option Value × Row)) :
    List.zipWith List.cons (parts.map Prod.fst) (parts.map Prod.snd) =
      parts.map (fun part => part.1 :: part.2) := by
  induction parts <;> simp_all

private theorem packColumns_exact {fields : List Field} {rows : List Row} {columns : List NamedColumn}
    (written : packColumns fields rows = .ok columns) :
    columns.map NamedColumn.field = fields ∧
      Body.rowsOfColumns rows.length (columns.map fun c => c.values.observe) = rows := by
  induction fields generalizing rows columns with
  | nil =>
    by_cases all : rows.all List.isEmpty = true
    · simp [packColumns, all] at written
      subst columns
      exact ⟨rfl, emptyRows all⟩
    · simp [packColumns, all] at written
  | cons field fields ih =>
    rw [packColumns] at written
    cases split : rows.mapM splitRow with
    | error cause => simp [split, Bind.bind, Except.bind] at written
    | ok parts =>
      cases head : packColumn field (parts.map Prod.fst) with
      | error cause => simp [split, head, Bind.bind, Except.bind] at written
      | ok column =>
        cases tail : packColumns fields (parts.map Prod.snd) with
        | error cause => simp [split, head, tail, Bind.bind, Except.bind] at written
        | ok rest =>
          simp [split, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at written
          subst columns
          obtain ⟨fieldEq, slotsEq⟩ := packColumn_exact head
          obtain ⟨fieldsEq, rowsEq⟩ := ih tail
          have whole := splitRow_exact split
          have lengths : rows.length = (parts.map Prod.snd).length := by
            rw [← whole, List.length_map, List.length_map]
          refine ⟨by simp [fieldEq, fieldsEq], ?_⟩
          change List.zipWith List.cons column.values.observe
            (Body.rowsOfColumns rows.length (rest.map fun c => c.values.observe)) = rows
          rw [slotsEq, lengths, rowsEq, zipParts, whole]

end Silmaril.Formats.Arrow.Writer

namespace Silmaril.Proofs.Formats.Arrow.Writer

open Silmaril.Formats Silmaril.Formats.Arrow

theorem packRows_exact {fields : List Field} {rows : List Row} {batch : Arrow.Writer.BatchInput}
    (written : Arrow.Writer.packRows fields rows = .ok batch) :
    batch.fields = fields ∧ batch.observe = rows := by
  cases packed : Arrow.Writer.packColumns fields rows with
  | error cause => simp [Arrow.Writer.packRows, packed, Except.map] at written
  | ok columns =>
    simp [Arrow.Writer.packRows, packed, Except.map] at written
    subst batch
    exact Arrow.Writer.packColumns_exact packed

end Silmaril.Proofs.Formats.Arrow.Writer

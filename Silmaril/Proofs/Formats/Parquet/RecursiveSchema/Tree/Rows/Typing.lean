module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection.Defs

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Rows

open Silmaril.Formats.Parquet.RecursiveSchema
open Silmaril.Formats.Arrow.RecursiveSchema (FieldKind)
open Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows (Cell CellFits RowFits Row Value)
open Tree.Rows.Projection

private theorem fold_typed {α β : Type} {typed : α → Prop} {fold : β → α → Option β}
    (step : ∀ state item out, fold state item = some out → typed item)
    {items : List α} {initial result : β}
    (accepted : items.foldlM fold initial = some result) :
    ∀ item ∈ items, typed item := by
  induction items generalizing initial with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldlM_cons] at accepted
    cases done : fold initial head with
    | none => simp [done, bind, Option.bind] at accepted
    | some next =>
      simp only [done, bind, Option.bind] at accepted
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · exact step _ _ _ done
      · exact ih accepted _ member

private theorem fit_elements {A : Type} [FieldKind A] {field : Silmaril.Formats.Arrow.RecursiveSchema.Field A}
    {elements : List Cell} (fits : ∀ element ∈ elements, CellFits field element) :
    RowFits (List.replicate elements.length field) elements := by
  induction elements with
  | nil => exact .nil
  | cons first rest ih =>
    exact .cons (fits first (by simp)) (ih (fun value member => fits value (by simp [member])))

private theorem fields_typed {K A State : Type} [FieldKind A] (leafKind : K → A)
    {project : Repeated.Field K → Nat → Cell → State → Option State}
    (one : ∀ field atColumn value input output,
      project field atColumn value input = some output → CellFits (field.arrowFor leafKind) value)
    {widths : Array Nat} {shape : List (Repeated.Field K)} {row : Row}
    {atColumn : Nat} {input output : State}
    (accepted : fields project widths shape row atColumn input = some output) :
    RowFits (shape.map (Repeated.Field.arrowFor leafKind)) row := by
  induction shape generalizing row atColumn input with
  | nil =>
    cases row with
    | nil => exact .nil
    | cons _ _ => simp [fields] at accepted
  | cons field tail ih =>
    cases row with
    | nil => simp [fields] at accepted
    | cons value rest =>
      rw [fields] at accepted
      cases done : project field atColumn value input with
      | none => simp [done, bind, Option.bind] at accepted
      | some next =>
        simp only [done, bind, Option.bind] at accepted
        exact .cons (one _ _ _ _ _ done) (ih accepted)

private theorem leaf_typed {plan : Repeated.Leaf} {value : Cell}
    (signed : (ListPath.Rows.signedWord plan.kind value).isSome = true) :
    CellFits (Repeated.Field.leaf plan).arrow value := by
  cases plan with
  | mk site kind steps =>
    cases kind <;> cases value with
    | none => contradiction
    | some value =>
      cases value <;> simp [ListPath.Rows.signedWord] at signed
      rw [Repeated.Field.arrow, Repeated.Field.arrowFor, Kind.arrow]
      first | exact .int32 | exact .int64

private theorem cell_typed {K A Payload State : Type} [FieldKind A]
    (model : Tree.Occurrences.Cells K Payload Value) (leafKind : K → A)
    (leafFits : ∀ (plan : Repeated.Leaf K) value,
      (model.write plan.kind (some value)).isSome = true →
      CellFits ((Repeated.Field.leaf plan).arrowFor leafKind) (some value))
    (structs : model.structCells = Value.structCells) (lists : model.listCells = Value.listCells)
    (append : Push State Payload) (widths : Array Nat) (depth : Nat) (levels : Levels)
    (field : Repeated.Field K) (atColumn : Nat) (value : Cell) (input output : State)
    (accepted : cellFor model append widths depth levels field atColumn value input = some output) :
    CellFits (field.arrowFor leafKind) value := by
  induction depth generalizing levels field atColumn value input output with
  | zero => simp [cellFor] at accepted
  | succ depth ih =>
    cases field with
    | leaf plan =>
      cases value with
      | none =>
        by_cases nullable : plan.site.nullable = true
        · rw [Repeated.Field.arrowFor, nullable]
          exact .null
        · simp [cellFor, nullable] at accepted
      | some value =>
        apply leafFits
        cases word : model.write plan.kind (some value) with
        | none => simp [cellFor, word, bind, Option.bind] at accepted
        | some word => simp
    | group site children =>
      cases value with
      | none =>
        by_cases nullable : site.nullable = true
        · rw [Repeated.Field.arrowFor, nullable]
          exact .null
        · simp [cellFor, nullable] at accepted
      | some value =>
        cases value <;> simp only [cellFor, structs, Value.structCells, bind, Option.bind] at accepted
        any_goals contradiction
        rw [Repeated.Field.arrowFor]
        exact .struct (fields_typed leafKind (fun _ _ _ _ _ read => ih _ _ _ _ _ _ read) accepted)
    | list site wrapper element =>
      cases value with
      | none =>
        by_cases nullable : site.nullable = true
        · rw [Repeated.Field.arrowFor, nullable]
          exact .null
        · simp [cellFor, nullable] at accepted
      | some value =>
        cases value <;> simp only [cellFor, lists, Value.listCells, bind, Option.bind] at accepted
        any_goals contradiction
        rename_i values
        rw [Repeated.Field.arrowFor]
        cases values with
        | nil => exact CellFits.list (elements := []) .nil
        | cons first tail =>
          let inside : Levels := ⟨levels.definition + site.nullable.toNat + 1, levels.repetition, levels.depth + 1⟩
          change ((cellFor model append widths depth inside element atColumn first input).bind fun initial =>
            tail.foldlM (fun traced value =>
              cellFor model append widths depth { inside with repetition := inside.depth } element atColumn value traced) initial) =
              some output at accepted
          cases head : cellFor model append widths depth inside element atColumn first input with
          | none => simp [head, Option.bind] at accepted
          | some initial =>
            simp only [head, Option.bind] at accepted
            exact CellFits.list (elements := first :: tail) (.cons (ih _ _ _ _ _ _ head) (fit_elements
              (fold_typed (fun _ _ _ got => ih _ _ _ _ _ _ got) accepted)))

public theorem traceFor_typed {K A Payload : Type} [FieldKind A]
    (model : Tree.Occurrences.Cells K Payload Value) (leafKind : K → A)
    (leafFits : ∀ (plan : Repeated.Leaf K) value,
      (model.write plan.kind (some value)).isSome = true →
      CellFits ((Repeated.Field.leaf plan).arrowFor leafKind) (some value))
    (structs : model.structCells = Value.structCells) (lists : model.listCells = Value.listCells)
    {widths : Array Nat} {fieldCount depth : Nat} {schema : List (Repeated.Field K)}
    {rows : List Row} {out : Traces Payload}
    (accepted : traceFor model widths fieldCount depth schema rows = some out) :
    ∀ row ∈ rows, RowFits (schema.map (Repeated.Field.arrowFor leafKind)) row := by
  unfold traceFor foldFor at accepted
  cases folded : rows.foldlM (fun columns row => fields (cellFor model emit widths depth {}) widths schema row 0 columns)
      (Array.replicate fieldCount []) with
  | none => simp [folded, bind, Option.bind] at accepted
  | some traces =>
    exact fold_typed (fun _ _ _ read => fields_typed leafKind
      (fun _ _ _ _ _ projected =>
        cell_typed model leafKind leafFits structs lists emit _ _ _ _ _ _ _ _ projected) read) folded

public theorem trace_typed {widths : Array Nat} {fieldCount depth : Nat} {schema : List Repeated.Field}
    {rows : List Row} {out : Traces} (accepted : trace widths fieldCount depth schema rows = some out) :
    ∀ row ∈ rows, RowFits (schema.map Repeated.Field.arrow) row :=
  traceFor_typed Tree.Occurrences.signedCells Kind.arrow (fun _ _ => leaf_typed) rfl rfl accepted

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Rows

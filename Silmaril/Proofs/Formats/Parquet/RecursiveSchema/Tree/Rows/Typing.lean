module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection.Defs

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Rows

open Silmaril.Formats.Parquet.RecursiveSchema
open Silmaril.Formats.Arrow.RecursiveSchema (Field FieldKind)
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

private theorem fit_elements {K A Payload V : Type} [FieldKind A]
    {model : Tree.Occurrences.Cells K Payload V} {kindOf : K → A}
    {fits : Field A → Option V → Prop} {rowsFit : List (Field A) → List (Option V) → Prop}
    (typing : Typing model kindOf fits rowsFit) {field : Field A}
    {elements : List (Option V)} (accepted : ∀ element ∈ elements, fits field element) :
    rowsFit (List.replicate elements.length field) elements := by
  induction elements with
  | nil => exact typing.nil
  | cons first rest ih =>
    exact typing.cons (accepted first (by simp)) (ih (fun value member => accepted value (by simp [member])))

private theorem fields_typed {K A Payload V State : Type} [FieldKind A]
    {model : Tree.Occurrences.Cells K Payload V} {kindOf : K → A}
    {fits : Field A → Option V → Prop} {rowsFit : List (Field A) → List (Option V) → Prop}
    (typing : Typing model kindOf fits rowsFit)
    {project : Repeated.Field K → Nat → Option V → State → Option State}
    (one : ∀ field atColumn value input output,
      project field atColumn value input = some output → fits (field.arrowFor kindOf) value)
    {widths : Array Nat} {shape : List (Repeated.Field K)} {row : List (Option V)}
    {atColumn : Nat} {input output : State}
    (accepted : fields project widths shape row atColumn input = some output) :
    rowsFit (shape.map (Repeated.Field.arrowFor kindOf)) row := by
  induction shape generalizing row atColumn input with
  | nil =>
    cases row with
    | nil => exact typing.nil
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
        exact typing.cons (one _ _ _ _ _ done) (ih accepted)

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

private theorem cell_typed {K A Payload V State : Type} [FieldKind A]
    {model : Tree.Occurrences.Cells K Payload V} {kindOf : K → A}
    {fits : Field A → Option V → Prop} {rowsFit : List (Field A) → List (Option V) → Prop}
    (typing : Typing model kindOf fits rowsFit)
    (append : Push State Payload) (widths : Array Nat) (depth : Nat) (levels : Levels)
    (field : Repeated.Field K) (atColumn : Nat) (value : Option V) (input output : State)
    (accepted : cellFor model append widths depth levels field atColumn value input = some output) :
    fits (field.arrowFor kindOf) value := by
  induction depth generalizing levels field atColumn value input output with
  | zero => simp [cellFor] at accepted
  | succ depth ih =>
    cases field with
    | leaf plan =>
      cases value with
      | none =>
        by_cases nullable : plan.site.nullable = true
        · rw [Repeated.Field.arrowFor, nullable]
          exact typing.null
        · simp [cellFor, nullable] at accepted
      | some value =>
        apply typing.leaf
        cases word : model.write plan.kind (some value) with
        | none => simp [cellFor, word, bind, Option.bind] at accepted
        | some word => simp
    | group site children =>
      cases value with
      | none =>
        by_cases nullable : site.nullable = true
        · rw [Repeated.Field.arrowFor, nullable]
          exact typing.null
        · simp [cellFor, nullable] at accepted
      | some value =>
        cases parts : model.structCells value with
        | none => simp [cellFor, parts, bind, Option.bind] at accepted
        | some values =>
          simp only [cellFor, parts, bind, Option.bind] at accepted
          rw [Repeated.Field.arrowFor]
          exact typing.struct parts (fields_typed typing (fun _ _ _ _ _ read => ih _ _ _ _ _ _ read) accepted)
    | list site wrapper element =>
      cases value with
      | none =>
        by_cases nullable : site.nullable = true
        · rw [Repeated.Field.arrowFor, nullable]
          exact typing.null
        · simp [cellFor, nullable] at accepted
      | some value =>
        cases parts : model.listCells value with
        | none => simp [cellFor, parts, bind, Option.bind] at accepted
        | some values =>
          rw [Repeated.Field.arrowFor]
          cases values with
          | nil => exact typing.list parts typing.nil
          | cons first tail =>
            simp only [cellFor, parts, bind, Option.bind] at accepted
            let inside : Levels := ⟨levels.definition + site.nullable.toNat + 1, levels.repetition, levels.depth + 1⟩
            change ((cellFor model append widths depth inside element atColumn first input).bind fun initial =>
              tail.foldlM (fun traced value =>
                cellFor model append widths depth { inside with repetition := inside.depth } element atColumn value traced) initial) =
                some output at accepted
            cases head : cellFor model append widths depth inside element atColumn first input with
            | none => simp [head, Option.bind] at accepted
            | some initial =>
              simp only [head, Option.bind] at accepted
              exact typing.list parts (typing.cons (ih _ _ _ _ _ _ head) (fit_elements typing
                (fold_typed (fun _ _ _ got => ih _ _ _ _ _ _ got) accepted)))

public theorem typed_for {K A Payload V : Type} [FieldKind A]
    {model : Tree.Occurrences.Cells K Payload V} {kindOf : K → A}
    {fits : Field A → Option V → Prop} {rowsFit : List (Field A) → List (Option V) → Prop}
    (typing : Typing model kindOf fits rowsFit)
    {widths : Array Nat} {fieldCount depth : Nat} {schema : List (Repeated.Field K)}
    {rows : List (List (Option V))} {out : Traces Payload}
    (accepted : traceFor model widths fieldCount depth schema rows = some out) :
    ∀ row ∈ rows, rowsFit (schema.map (Repeated.Field.arrowFor kindOf)) row := by
  unfold traceFor foldFor at accepted
  cases folded : rows.foldlM (fun columns row => fields (cellFor model emit widths depth {}) widths schema row 0 columns)
      (Array.replicate fieldCount []) with
  | none => simp [folded, bind, Option.bind] at accepted
  | some traces =>
    exact fold_typed (fun _ _ _ read => fields_typed typing
      (fun _ _ _ _ _ projected =>
        cell_typed typing emit _ _ _ _ _ _ _ _ projected) read) folded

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
  refine typed_for ⟨.nil, .cons, .null, leafFits, ?_, ?_⟩ accepted
  · intro name nullable children value fields found typed
    cases value <;> simp [structs, Value.structCells] at found
    cases found
    exact .struct typed
  · intro name nullable child value elements found typed
    cases value <;> simp [lists, Value.listCells] at found
    cases found
    exact .list typed

public theorem trace_typed {widths : Array Nat} {fieldCount depth : Nat} {schema : List Repeated.Field}
    {rows : List Row} {out : Traces} (accepted : trace widths fieldCount depth schema rows = some out) :
    ∀ row ∈ rows, RowFits (schema.map Repeated.Field.arrow) row :=
  traceFor_typed Tree.Occurrences.signedCells Kind.arrow (fun _ _ => leaf_typed) rfl rfl accepted

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Rows

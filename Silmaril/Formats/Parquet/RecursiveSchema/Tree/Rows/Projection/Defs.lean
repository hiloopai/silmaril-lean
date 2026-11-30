module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Defs

/-! Project logical rows to canonical physical leaf traces. Column
accumulators append in reverse to keep projection linear in emitted slots. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection

open RecursiveSchema.ListPath.Rows (Atom)
open RecursiveSchema.Chunk (Word)
open Arrow.RecursiveSchema.Batch.Rows (Cell Row)
open Occurrences (Cells signedCells width)

@[expose] public section

structure Levels where
  definition : Nat := 0
  repetition : Nat := 0
  depth : Nat := 0

abbrev Traces (Payload : Type := Word) := Array (List (Atom Payload))
abbrev Push (State : Type) (Payload : Type := Word) := State → Nat → Atom Payload → Option State

/-- Typing rules for the logical cells emitted by a compatible row model. -/
structure Typing {K A Payload Value : Type} [Arrow.RecursiveSchema.FieldKind A]
    (model : Occurrences.Cells K Payload Value) (leafKind : K → A)
    (fits : Arrow.RecursiveSchema.Field A → Option Value → Prop)
    (rowsFit : List (Arrow.RecursiveSchema.Field A) → List (Option Value) → Prop) : Prop where
  nil : rowsFit [] []
  cons : ∀ {field fields cell cells}, fits field cell → rowsFit fields cells → rowsFit (field :: fields) (cell :: cells)
  null : ∀ {name kind children}, fits (.node name true kind children) none
  leaf : ∀ (plan : Repeated.Leaf K) value, (model.write plan.kind (some value)).isSome = true →
    fits ((Repeated.Field.leaf plan).arrowFor leafKind) (some value)
  struct : ∀ {name nullable children value fields}, model.structCells value = some fields → rowsFit children fields →
    fits (.node name nullable (Arrow.RecursiveSchema.FieldKind.ofWire .struct) children) (some value)
  list : ∀ {name nullable child value elements}, model.listCells value = some elements →
    rowsFit (List.replicate elements.length child) elements →
    fits (.node name nullable (Arrow.RecursiveSchema.FieldKind.ofWire .list) [child]) (some value)

end

variable {K Payload Value State : Type}

public def emit (columns : Traces Payload) (atColumn : Nat) (atom : Atom Payload) : Option (Traces Payload) :=
  if atColumn < columns.size then some (columns.modify atColumn (atom :: ·)) else none

public def markers (append : Push State Payload) (atom : Atom Payload) :
    Nat → Nat → State → Option State
  | 0, _, columns => some columns
  | count + 1, atColumn, columns => do
    markers append atom count (atColumn + 1) (← append columns atColumn atom)

@[expose] public def fields
    (project : Repeated.Field K → Nat → Option Value → State → Option State)
    (widths : Array Nat) : List (Repeated.Field K) → List (Option Value) → Nat → State → Option State
  | [], [], _, columns => some columns
  | field :: tail, value :: rest, atColumn, columns => do
    let projected ← project field atColumn value columns
    fields project widths tail rest (atColumn + width widths field) projected
  | _, _, _, _ => none

@[expose] public def cellFor (model : Cells K Payload Value) (append : Push State Payload) (widths : Array Nat) :
    Nat → Levels → Repeated.Field K → Nat → Option Value → State → Option State
  | 0, _, _, _, _, _ => none
  | fuel + 1, levels, field, atColumn, value, columns => do
    match field with
    | .leaf plan =>
      match value with
      | none =>
        if plan.site.nullable then append columns atColumn ⟨levels.repetition, levels.definition, none⟩ else none
      | some _ =>
        let word ← model.write plan.kind value
        append columns atColumn ⟨levels.repetition, levels.definition + plan.site.nullable.toNat, some word⟩
    | .group site children =>
      match value with
      | none =>
        if site.nullable then
          markers append ⟨levels.repetition, levels.definition, none⟩ (width widths field) atColumn columns
        else none
      | some present =>
        let values ← model.structCells present
        let inside := { levels with definition := levels.definition + site.nullable.toNat }
        fields (cellFor model append widths fuel inside) widths children values atColumn columns
    | .list site _ element =>
      let empty := levels.definition + site.nullable.toNat
      match value with
      | none =>
        if site.nullable then
          markers append ⟨levels.repetition, levels.definition, none⟩ (width widths field) atColumn columns
        else none
      | some present =>
        match ← model.listCells present with
        | [] => markers append ⟨levels.repetition, empty, none⟩ (width widths field) atColumn columns
        | first :: tail =>
          let inside : Levels := ⟨empty + 1, levels.repetition, levels.depth + 1⟩
          let head ← cellFor model append widths fuel inside element atColumn first columns
          let later := { inside with repetition := inside.depth }
          tail.foldlM (fun traced value => cellFor model append widths fuel later element atColumn value traced) head

@[expose] public def cell (append : Push State) (widths : Array Nat) :
    Nat → Levels → Repeated.Field → Nat → Cell → State → Option State :=
  cellFor signedCells append widths

@[expose] public def foldFor (model : Cells K Payload Value) (append : Push State Payload) (widths : Array Nat)
    (depth : Nat) (schema : List (Repeated.Field K)) (rows : List (List (Option Value))) (initial : State) : Option State :=
  rows.foldlM (fun columns row => fields (cellFor model append widths depth {}) widths schema row 0 columns) initial

@[expose] public def fold (append : Push State) (widths : Array Nat)
    (depth : Nat) (schema : List Repeated.Field) (rows : List Row) (initial : State) : Option State :=
  foldFor signedCells append widths depth schema rows initial

/-- Count the physical demand on each original leaf before retaining any slot
arrays. The count uses the same traversal and cell checks as the trace. -/
public def countsFor (model : Cells K Payload Value) (widths : Array Nat) (fieldCount depth : Nat)
    (schema : List (Repeated.Field K)) (rows : List (List (Option Value))) : Option (Array Nat) :=
  foldFor model (fun slots column _ =>
    if column < slots.size then some (slots.modify column (· + 1)) else none)
    widths depth schema rows (Array.replicate fieldCount 0)

@[expose] public def counts (widths : Array Nat) (fieldCount depth : Nat) (schema : List Repeated.Field)
    (rows : List Row) : Option (Array Nat) :=
  countsFor signedCells widths fieldCount depth schema rows

/-- Regenerate every leaf trace from the logical shape and cells alone. -/
@[expose] public def traceFor (model : Cells K Payload Value) (widths : Array Nat) (fieldCount depth : Nat)
    (schema : List (Repeated.Field K)) (rows : List (List (Option Value))) : Option (Traces Payload) := do
  let reversed ← foldFor model emit widths depth schema rows (Array.replicate fieldCount [])
  return reversed.map List.reverse

@[expose] public def trace (widths : Array Nat) (fieldCount depth : Nat) (schema : List Repeated.Field)
    (rows : List Row) : Option Traces :=
  traceFor signedCells widths fieldCount depth schema rows

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection

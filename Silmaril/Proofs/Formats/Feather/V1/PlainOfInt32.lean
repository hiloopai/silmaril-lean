module

public import Silmaril.Formats.Feather.V1.Plain.Defs
public import Silmaril.Formats.Feather.Lattice.Defs
import Init.Omega

public section

/-! Every witness of the V1 INT32 profile is a witness of the V1 nullable PLAIN
profile, for the same metadata, with the INT32 observation carried by
`Lattice.v1Table`. -/

namespace Silmaril.Proofs.Formats.Feather.V1.PlainOfInt32

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.Lattice (v1Table)

def cell (value : Int) : Option Value := some (.int32 (Int32.ofInt value))

theorem ofInt_signed32 (word : Nat) : Int32.ofInt (Int32.signed32 word) = Int32.ofNat word := by
  unfold Int32.signed32
  split
  · simp [Int32.ofInt, Int32.ofNat]
  · rw [Int32.ofInt_sub]
    have : Int32.ofInt (2 ^ 32) = 0 := by decide
    rw [this]
    simp [Int32.ofInt, Int32.ofNat]

theorem getD_of_lt {α : Type} {list : List α} {i : Nat} (default : α) (h : i < list.length) :
    list.getD i default = list[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem filter_false_nil : ∀ list : List Nat, list.filter (fun _ => false) = []
  | [] => rfl
  | _ :: list => by simp [List.filter, filter_false_nil list]

theorem zipWith_cons_range {α : Type} {n : Nat} (column : List α) (length : column.length = n)
    (default : α) (rest : Nat → List α) :
    List.zipWith List.cons column ((List.range n).map rest) =
      (List.range n).map fun i => column.getD i default :: rest i := by
  apply List.ext_getElem
  · simp [length]
  · intro i h₁ h₂
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    rw [getD_of_lt default (by simp at h₂; omega)]

theorem rowsOfColumns_eq {n : Nat} :
    ∀ (columns : List (List (Option Value))), (∀ column ∈ columns, column.length = n) →
      Body.rowsOfColumns n columns =
        (List.range n).map fun i => columns.map fun column => column.getD i none
  | [], _ => by
    simp [Body.rowsOfColumns, List.map_const']
  | column :: columns, lengths => by
    have rest := rowsOfColumns_eq columns fun c h => lengths c (List.mem_cons_of_mem _ h)
    simp only [Body.rowsOfColumns, List.foldr_cons] at rest ⊢
    rw [rest, zipWith_cons_range column (lengths column List.mem_cons_self) none]
    simp

theorem rows_eq {n : Nat} (values : List (List Int))
    (lengths : ∀ column ∈ values, column.length = n) :
    (Int32.transpose n values).map (fun row => row.map cell) =
      Body.rowsOfColumns n (values.map fun column => column.map cell) := by
  rw [rowsOfColumns_eq _ (by
    intro column member
    obtain ⟨source, inValues, rfl⟩ := List.mem_map.mp member
    simpa using lengths source inValues)]
  simp only [Int32.transpose, List.map_map]
  apply List.map_congr_left
  intro i member
  simp only [List.mem_range] at member
  simp only [Function.comp, List.map_map]
  apply List.map_congr_left
  intro column inValues
  have inside : i < column.length := by rw [lengths column inValues]; exact member
  show cell (column.getD i 0) = (column.map cell).getD i none
  rw [getD_of_lt 0 inside, getD_of_lt none (by simpa using inside)]
  simp

theorem column_of_int32 {input : KBytes} {n start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {values : List Int}
    (wire : Int32.ColumnWire input n start column values) :
    Plain.ColumnWire input n start column (values.map cell) ∧ column.values.type = .int32 ∧
      values.length = n := by
  have bitmap : Plain.bitmapLength column.values = 0 := by
    simp [Plain.bitmapLength, wire.nullFree]
  have valid : ∀ i, Plain.validAt input column.values start i = true := by
    intro i; simp [Plain.validAt, wire.nullFree]
  refine ⟨⟨by simp [Plain.admitted, wire.type], wire.encoding, wire.length, wire.offset,
    wire.aligned, ?_, ?_, ?_, ?_⟩, wire.type, ?_⟩
  · simp [Plain.totalBytesOf, Plain.intWidth, wire.type, bitmap, wire.totalBytes, wire.length]
  · intro isUtf8; rw [wire.type] at isUtf8; cases isUtf8
  · rw [wire.values]
    simp only [Int32.columnValues, List.map_map]
    apply List.map_congr_left
    intro i _
    simp [cell, Plain.cellAt, wire.type, Plain.int32Cell, valid, bitmap, Int32.int32At,
      ofInt_signed32]
  · simp [valid, wire.nullFree, filter_false_nil]
  · rw [wire.values]; simp [Int32.columnValues]

theorem columns_of_int32 {input : KBytes} {n : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {values : List (List Int)},
      Int32.ColumnsWire input n cursor columns values stop →
      Plain.ColumnsWire input n cursor columns (values.map fun column => column.map cell) stop ∧
        (∀ column ∈ columns, column.values.type = .int32) ∧
        (∀ column ∈ values, column.length = n)
  | _, _, _, _, .nil cursor => ⟨.nil cursor, by simp, by simp⟩
  | _, _, _, _, .cons first rest => by
    obtain ⟨plain, type, length⟩ := column_of_int32 first
    obtain ⟨plainRest, types, lengths⟩ := columns_of_int32 rest
    refine ⟨.cons plain ?_, ?_, ?_⟩
    · rw [first.totalBytes]; exact plainRest
    · intro column member
      rcases List.mem_cons.mp member with rfl | inRest
      · exact type
      · exact types column inRest
    · intro column member
      rcases List.mem_cons.mp member with rfl | inRest
      · exact length
      · exact lengths column inRest

theorem wire_of_int32 {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {values : List (List Int)} {observation : Int32.Observation}
    (wire : Int32.Wire framing table values observation) :
    Plain.Wire framing table (values.map fun column => column.map cell) (v1Table observation) := by
  obtain ⟨plain, types, lengths⟩ := columns_of_int32 wire.layout
  refine ⟨wire.metadata, wire.headerPadding, plain, ?_, ?_⟩
  · simp only [v1Table, wire.fields, List.map_map]
    apply List.map_congr_left
    intro column member
    simp [Plain.fieldOf, types column member, Plain.fieldType]
  · simp only [v1Table, wire.rows]
    exact rows_eq values lengths

end Silmaril.Proofs.Formats.Feather.V1.PlainOfInt32

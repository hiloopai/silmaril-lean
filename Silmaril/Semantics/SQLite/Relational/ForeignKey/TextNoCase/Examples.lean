module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Thms
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Defs

namespace Silmaril.SQLite.Relational.ForeignKey.TextNoCase.Examples

-- Replace the inherited constraint with just a created BINARY index.
private abbrev bare : TableSchema Affinity Unit := { parent with uniqueKeys := [] }

private def binary : IndexDecl Unit where
  table := "p"
  unique := true
  columns := [{ term := .column "k", collation := some "binary" }]

private theorem mismatch : resolve (I := child.Index) (explicit fk) bare [binary] = none := by decide_cbv

private def incompatible (cs : CheckedTable model sem child) : Snapshot model sem where
  tables n := if n == "p" then some ⟨bare, .empty⟩ else if n == "c" then some ⟨child, cs⟩ else none
  objects := { indices := fun n => if n == "i" then some binary else none }

-- Resolution fails before examining any child, even a NULL.
example (cs : CheckedTable model sem child) :
    diagnostics model sem (incompatible cs) ["i"] "c" cs (explicit fk) 0 = none := by
  simp [diagnostics, incompatible, show (explicit fk).parentTable = "p" from rfl, mismatch]

example : resolve { (explicit fk) with parentColumns := none } parent [] = none := rfl

private def nul : Text := ⟨.utf8, ⟨#[65, 0, 66]⟩⟩
private def invalid : Text := ⟨.utf8, ⟨#[255]⟩⟩
#guard !supported (.text nul) && !supported (.text invalid)
#guard !supported (.text ⟨.utf16le, ⟨#[65, 0]⟩⟩) && !supported (.integer 7)

private def table (isParent : Bool) (keys : List (Option String)) :
    Option (CheckedTable model sem (schema isParent)) :=
  CheckedTable.check (keys.zipIdx.map fun (k, i) =>
    TableRow.ofCells (Int64.ofNat (i + 1)) fun _ => match k with
      | none => ⟨.null, rfl⟩
      | some s => ⟨.text (.utf8 s), rfl⟩)

#guard (table true [some "Ab", some "aB"]).isNone

/-- Catalog lookup, checked recount and individual diagnostics from the same tables. -/
public def observe (parents children : List (Option String)) :
    Option (Bool × Nat × List (Option Int)) := do
  let d : Store := ⟨← table false children, ← table true parents⟩
  guard d.admitted
  let cols ← resolve (explicit fk) parent []
  let count ← checkedCount sem cols d.c.rows d.p.rows
  let bad ← diagnostics model sem d.snapshot [] "c" d.c (explicit fk) 0
  return (fk.holds d.snapshot.tables d.c, count, bad.map fun b => b.rowId.map Int64.toInt)

#guard observe [some "Ab", none, none] [some "aB", none, some "Ab "] ==
  some (false, 1, [some 3])
#guard observe [] [none] == some (true, 0, [])
#guard (observe [some "A\x00B"] []).isNone
#guard (observe [] [some "A\x00B"]).isNone

end Silmaril.SQLite.Relational.ForeignKey.TextNoCase.Examples

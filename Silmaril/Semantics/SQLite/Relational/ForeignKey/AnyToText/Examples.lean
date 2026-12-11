module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.AnyToText.Thms
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.AnyToText.Defs

namespace Silmaril.SQLite.Relational.ForeignKey.AnyToText.Examples

open TextNoCase (model sem parent fk)

private def fixture (ps : List (Option String)) (cs : List SqlValue) : Option Store := do
  let p : CheckedTable model sem parent ← CheckedTable.check (ps.zipIdx.map fun (k, i) =>
    TableRow.ofCells (Int64.ofNat (i + 1)) fun _ => match k with
      | none => ⟨.null, rfl⟩
      | some s => ⟨.text (.utf8 s), rfl⟩)
  let c : CheckedTable model sem child ← CheckedTable.check (cs.zipIdx.map fun (k, i) =>
    TableRow.ofCells (Int64.ofNat (i + 1)) fun _ => ⟨k, rfl⟩)
  let d : Store := ⟨c, p⟩
  guard d.admitted
  return d

/-- Run the existing scalar-backed checkers and compare rowids to the decimal-byte predicate. -/
public def observe (ps : List (Option String)) (cs : List SqlValue) :
    Option (Bool × Nat × List (Option Int)) := do
  let d ← fixture ps cs
  let cols ← resolve (explicit fk) parent []
  let count ← checkedCount sem cols d.c.rows d.p.rows
  let bad ← diagnostics model sem d.snapshot [] "c" d.c (explicit fk) 0
  guard (bad.map (·.rowId) == (violations d).map (·.rowId?))
  return (fk.holds d.snapshot.tables d.c, count, bad.map fun b => b.rowId.map Int64.toInt)

#guard observe [some "7"] [.integer 7, .text (.utf8 "007"), .null] == some (false, 1, [some 2])
#guard observe [some "007"] [.integer 7, .text (.utf8 "007")] == some (false, 1, [some 1])
#guard decimalBytes Int64.minValue == "-9223372036854775808".toUTF8.data.toList
#guard decimalBytes Int64.maxValue == "9223372036854775807".toUTF8.data.toList

-- The ANY storage class alone does not justify a comparison.
#guard (fixture [] [.blob ⟨#[55]⟩]).isNone
#guard (fixture [] [SqlValue.ofRealBits 0]).isNone
#guard (fixture [] [.text ⟨.utf8, ⟨#[255]⟩⟩]).isNone
#guard (fixture [] [.text ⟨.utf16le, ⟨#[55, 0]⟩⟩]).isNone
#guard (fixture [some "A\x00B"] [.null]).isNone
#guard (fixture [] [.text (.utf8 "A\x00B")]).isNone

end Silmaril.SQLite.Relational.ForeignKey.AnyToText.Examples

module

import Silmaril.Formats.Xarray.Ops.Thms
meta import Silmaril.Formats.Xarray.Ops.Defs

/-! Checked examples of positional indexing, named-axis operations and cell policies. -/

open Silmaril.Formats.Xarray

private def grid : Variable Int String where
  axes := [⟨"x", 2⟩, ⟨"y", 3⟩]
  values := fun (x, y, ()) => 10 * (x.val : Int) + y.val
  attrs := [("unit", "count")]

private def yCoord (labels : List Nat) (indexed : Bool := true) : Coordinate Int Nat String :=
  .dimension { name := "y", labels, indexed }

private def left : Dataset Int Nat String where
  dataVars := [("a", grid)]
  coords := [yCoord [20, 10, 30]]

private def right : Dataset Int Nat String where
  dataVars := [("b", {
    axes := [⟨"y", 3⟩, ⟨"z", 2⟩, ⟨"x", 2⟩]
    values := fun (y, z, x, ()) => 100 * (y.val : Int) + 10 * (z.val : Int) + x.val })]
  coords := [yCoord [20, 10, 30]]

example : grid.values (1, 2, ()) = 12 := rfl
example : grid.get? [1, 2] = some (grid.values (1, 2, ())) :=
  grid.get?_toPositions (1, 2, ())
example : grid.get? [2, 1] = none := by decide
example : grid.get? [1] = none := by decide
example : grid.get? [1, 2, 0] = none := by decide

private def selected := left.sel? "a" "y" 10

#guard selected.map (·.axes) = some [⟨"x", 2⟩]
#guard selected.map (·.attrs) = some grid.attrs
#guard selected.bind (·.get? [1]) = some 11
#guard (grid.isel? "y" 1).bind (·.get? [1]) = some 11
#guard (grid.isel? "y" 3).isNone
#guard (grid.isel? "z" 0).isNone
#guard (left.sel? "a" "y" 99).isNone
#guard (left.sel? "a" "x" 0).isNone
#guard ({ left with coords := [yCoord [10, 10, 30]] }.sel? "a" "y" 10).isNone
#guard ({ left with coords := [yCoord [20, 10, 30] false] }.sel? "a" "y" 10).isNone

private def added := left.zipExact? "a" right "b" (· + ·)

-- Project by name despite the right operand's axis permutation and the inserted z axis.
#guard added.map (·.axes) = some [⟨"x", 2⟩, ⟨"y", 3⟩, ⟨"z", 2⟩]
#guard added.bind (·.get? [1, 2, 0]) = some 213
#guard added.bind (·.get? [1, 2, 1]) = some 223
#guard added.bind (·.get? [0, 1, 1]) = some 111
private def swapped := right.zipExact? "b" left "a" (· + ·)
#guard swapped.map (·.axes) = some [⟨"y", 3⟩, ⟨"z", 2⟩, ⟨"x", 2⟩]
#guard swapped.bind (·.get? [2, 0, 1]) = some 213

#guard (left.zipExact? "absent" right "b" (· + ·)).isNone
#guard (left.zipExact? "a" { right with coords := [yCoord [10, 20, 30]] } "b" (· + ·)).isNone
#guard (left.zipExact? "a" { right with coords := [] } "b" (· + ·)).isNone
#guard ({ left with coords := [] }.zipExact? "a"
  { right with coords := [yCoord [30, 20, 10] false] } "b" (· + ·)).bind (·.get? [1, 2, 0]) =
  some 213

private def scalar {α : Type} (value : α) : Dataset α Nat String where
  dataVars := [("s", { axes := [], values := fun () => value })]

private def vector {α : Type} (extent : Nat) (values : Fin extent → α) : Dataset α Nat String where
  dataVars := [("v", { axes := [⟨"x", extent⟩], values := fun (i, ()) => values i })]

#guard (left.zipExact? "a" (scalar (4 : Int)) "s" (· + ·)).bind (·.get? [1, 2]) = some 16
#guard ((scalar (3 : Int)).zipExact? "s" (scalar (4 : Int)) "s" (· + ·)).bind (·.get? []) = some 7
#guard ((grid.isel? "x" 1).bind (·.isel? "y" 2)).bind (·.get? []) = some 12
#guard (left.zipExact? "a" (vector 1 (fun _ => (4 : Int))) "v" (· + ·)).isNone

private def onlyY : Dataset Int Nat String where
  dataVars := (grid.isel? "x" 1).toList.map (fun value => ("a", value))
  coords := left.coords

private def disjoint := onlyY.zipExact? "a" (vector 2 (fun i => 100 * (i.val : Int))) "v" (· + ·)

#guard disjoint.map (·.axes) = some [⟨"y", 3⟩, ⟨"x", 2⟩]
#guard disjoint.bind (·.get? [2, 1]) = some 112

private def empty : Dataset Int Nat String := vector 0 Fin.elim0

private def emptyBroadcast := empty.zipExact? "v" (scalar (4 : Int)) "s" (· + ·)

#guard emptyBroadcast.map (·.axes) = some [⟨"x", 0⟩]
#guard emptyBroadcast.map (·.get? [0]) = some none
#guard (empty.zipExact? "v" empty "v" (· + ·)).isSome
#guard (empty.zipExact? "v" (vector 1 (fun _ => (4 : Int))) "v" (· + ·)).isNone
#guard (empty.dataVars.head?.bind fun (_, value) => value.isel? "x" 0).isNone

private def bounded := vector 2 (fun i => if i.val = 0 then (120 : Int8) else 5)
private def offset := scalar (10 : Int8)

-- Decode before addition for an exact integer result, or add in the signed 8-bit representation.
#guard (bounded.zipExact? "v" offset "s" (fun a b => a.toInt + b.toInt)).bind (·.get? [0]) =
  some 130
#guard ((bounded.zipExact? "v" offset "s" (· + ·)).bind (·.get? [0])).map Int8.toInt = some (-126)
#guard ((bounded.zipExact? "v" offset "s" (· + ·)).bind (·.get? [1])).map Int8.toInt = some 15

private def nullable := vector 2 (fun i => if i.val = 0 then some (120 : Int8) else none)
private def strictAdd (a b : Option Int8) : Option Int := do
  let x ← a
  let y ← b
  pure (x.toInt + y.toInt)

private def nullableSum := nullable.zipExact? "v" (scalar (some (10 : Int8))) "s" strictAdd

#guard nullableSum.map (·.get? [0]) = some (some (some 130))
#guard nullableSum.map (·.get? [1]) = some (some none)
#guard nullableSum.map (·.get? [2]) = some none
#guard (nullable.zipExact? "v" (scalar (none : Option Int8)) "s" strictAdd).bind (·.get? [0]) =
  some none

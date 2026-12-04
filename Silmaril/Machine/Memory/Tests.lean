module

public import Silmaril.Machine.Memory
public import Silmaril.Prelude.CellMap

/-! Elaboration checks for the cell-map names on byte cells, without any `open`.

Each receiver type (`CellMap Nat UInt8`, `ByteCells`, `PossibleString.Point UInt8`,
`PossibleString.BytePoint`) reaches the `CellMap` operations through dot notation, and the
legacy qualified names still elaborate to the same terms. -/

section
variable (c : Silmaril.CellMap Nat UInt8) (b : Silmaril.ByteCells)
  (p : Silmaril.PossibleString.Point UInt8) (q : Silmaril.PossibleString.BytePoint)
  (m : Silmaril.Machine.Memory) (i : Nat)

-- New receiver dot notation on every spelling of the type.
example : c.determinize = Silmaril.CellMap.determinize c := rfl
example : b.determinize = Silmaril.CellMap.determinize b := rfl
example : p.determinize = Silmaril.CellMap.determinize p := rfl
example : q.determinize = Silmaril.CellMap.determinize q := rfl
example : p.determinizeReader i = Silmaril.CellMap.singletonValue? (p i) := rfl
example : q.determinizeReader i = Silmaril.CellMap.singletonValue? (q i) := rfl

-- Legacy names and receivers.
example : Silmaril.Machine.Memory.determinize p = p.determinize := rfl
example : Silmaril.Machine.Memory.determinize b = b.determinize := rfl
example : m.point.determinize = m := Silmaril.Machine.Memory.determinize_point m
example : m.point = Silmaril.Machine.Memory.point m := rfl
example : Silmaril.PossibleString.support b =
    Silmaril.PossibleString.support (b : Silmaril.PossibleString.Point UInt8) := rfl
example : (m.readByte? i) = m i := rfl

-- The aliases are definitionally one type.
example : (c : Silmaril.ByteCells) = (c : Silmaril.PossibleString.BytePoint) := rfl
example : Silmaril.ByteCells = Silmaril.PossibleString.Point UInt8 := rfl
example : Silmaril.PossibleString.BytePoint = Silmaril.CellMap Nat UInt8 := rfl
end

-- The bridge reads singleton cells and drops ambiguity.
example : (Silmaril.CellMap.determinize fun i => if i = 0 then ({7} : Set UInt8) else ∅) 0 =
    some 7 := by
  rw [Silmaril.CellMap.determinize_eq]
  exact Silmaril.CellMap.singletonValue?_singleton 7

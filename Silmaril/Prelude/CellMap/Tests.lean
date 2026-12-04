module

public import Silmaril.Prelude.CellMap

/-! Elaboration checks for `CellMap` with an arbitrary address type, without any `open`. -/

section
variable {Addr : Type} {α : Type} (c : Silmaril.CellMap Addr α) (a : Addr)

example : c.determinizeReader a = Silmaril.CellMap.singletonValue? (c a) := rfl
example : Silmaril.CellMap.determinizeReader c a = c.determinizeReader a := rfl
example (v : α) (h : c a = {v}) : c.determinizeReader a = some v := by
  rw [Silmaril.CellMap.determinizeReader_apply, h, Silmaril.CellMap.singletonValue?_singleton]
end

example : (Silmaril.ByteCells) = (Nat → Set UInt8) := rfl
example (b : Silmaril.ByteCells) (i : Nat) : b.determinizeReader i =
    Silmaril.CellMap.singletonValue? (b i) := rfl

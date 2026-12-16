module

import Silmaril.Dwarf.Tables.Thms

open Silmaril.Dwarf Wire Tables

/-- Get the complete table extent from the outer cursors, including the header. -/
private def exampleLayout : Bool :=
  let c := Cursor.ofBytes ⟨#[1, 0, 0, 0, 9, 1, 0, 0, 0, 8]⟩
  match contribution .little c with
  | .error _ => false
  | .ok ((f, _), mid) =>
    match contribution .little mid with
    | .error _ => false
    | .ok ((g, _), rest) =>
      contiguous c.limit [⟨c.pos, mid.pos⟩, ⟨mid.pos, rest.pos⟩] && consistent f [g]

example : exampleLayout = true := by decide +kernel
example : contiguous 0 [] = true := by decide +kernel
example : contiguous 3 [⟨0, 1⟩, ⟨2, 3⟩] = false := by decide +kernel
example : contiguous 3 [⟨0, 2⟩, ⟨1, 3⟩] = false := by decide +kernel
example : contiguous 3 [⟨0, 2⟩] = false := by decide +kernel
example : consistent .dwarf32 [.dwarf32, .dwarf64] = false := by decide +kernel

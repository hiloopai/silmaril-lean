module

public import Silmaril.Wasm.Tools.Dwarf.Read.Defs
public import Silmaril.Dwarf.Wire.Defs

/-! # Run a checked field reader inside a Wasm section reader -/

@[expose] public section
namespace Silmaril.Wasm.Tools.Dwarf
open Silmaril.Dwarf.Wire

/-- Validate the ambient range, preserving the structured field error and the position
on failure. The checked readers share the section and advance within the range. -/
def checked {α : Type} (r : Reader α) : DR (Except Error α) := fun (bs, stop) start =>
  if h : start ≤ stop ∧ stop ≤ bs.size then
    match r ⟨bs, start, stop, h⟩ with
    | .error err => .ok (.error err, start)
    | .ok (v, rest) => .ok (.ok v, rest.pos)
  else .error errEof

end Silmaril.Wasm.Tools.Dwarf
end

module

public import Silmaril.Wasm.Tools.Dwarf.Wire.Defs

public section
namespace Silmaril.Wasm.Tools.Dwarf
open Silmaril.Dwarf.Wire

theorem checked_ok {α : Type} (r : Reader α) (c rest : Cursor) (v : α)
    (h : r c = .ok (v, rest)) :
    (checked r).run' c.data c.pos c.limit = .ok (.ok v, rest.pos) := by
  simp [DR.run', ReaderT.run, StateT.run, checked, c.bounded, h]

theorem checked_error {α : Type} (r : Reader α) (c : Cursor) (err : Error)
    (h : r c = .error err) :
    (checked r).run' c.data c.pos c.limit = .ok (.error err, c.pos) := by
  simp [DR.run', ReaderT.run, StateT.run, checked, c.bounded, h]

end Silmaril.Wasm.Tools.Dwarf
end

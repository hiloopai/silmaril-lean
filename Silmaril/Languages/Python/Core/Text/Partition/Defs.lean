module

public import Silmaril.Languages.Python.Core.Text.Defs

/-! # Split exact text at the first or last separator -/

@[expose] public section
namespace Silmaril.Languages.Python.Core

def Text.take (text : Text) (count : Nat) : Text :=
  ⟨text.points.take count, List.all_eq_true.mpr fun point member =>
    List.all_eq_true.mp text.valid point (List.mem_of_mem_take member)⟩

def Text.drop (text : Text) (count : Nat) : Text :=
  ⟨text.points.drop count, List.all_eq_true.mpr fun point member =>
    List.all_eq_true.mp text.valid point (List.mem_of_mem_drop member)⟩

/-- Search eligible starts in the selected direction. Overlapping separator
matches are candidates at every code-point offset. -/
def Text.partition? (receiver separator : Text) (reverse : Bool) : Option (Text × Text × Text) :=
  if separator.points.isEmpty then none
  else
    let count := separator.points.length
    let offsets := List.range (receiver.points.length + 1 - count)
    let ordered := if reverse then offsets.reverse else offsets
    let empty := Text.ofString ""
    match ordered.find? (fun offset => (receiver.points.drop offset).take count == separator.points) with
    | some offset => some (receiver.take offset, separator, receiver.drop (offset + count))
    | none => some (if reverse then (empty, empty, receiver) else (receiver, empty, empty))

end Silmaril.Languages.Python.Core

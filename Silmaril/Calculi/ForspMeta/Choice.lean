module

public import Silmaril.Calculi.ForspMeta.Enumerate

/-! # A guest word with either two replies or none -/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta.Choice
open Forsp

def lang : Rules String Nat := { quote := "quote" }

def program : ListConfig String Nat Unit Nat :=
  .start (Obj.list [.sym "ask"]) [("ask", .prim ())] [] 0

/-- The world distinguishes the two replies, including on failure. -/
def replies (enabled : Bool) : Replies String Nat Unit Nat := fun _ st =>
  if enabled then
    [(.next, { st with world := 1 }), (.fail (.primitive "refused"), { st with world := 2 })]
  else []

def spec (enabled : Bool) : PrimSpec String Nat Unit Nat := offered (replies enabled)

/-- After resolution and a successful reply, one return remains. -/
def success (extra : Nat) : ListResult String Nat Unit Nat :=
  let st := { program.store with world := 1 }
  match extra with
  | 0 => .more ⟨.code .nil, st, []⟩
  | _ + 1 => .done st

def refused : ListResult String Nat Unit Nat :=
  .error (.primitive "refused") { program.store with world := 2 }

end Silmaril.Calculi.ForspMeta.Choice

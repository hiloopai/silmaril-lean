module

public import Silmaril.Calculi.ForspElgot.Relational.Defs
public import Silmaril.Calculi.ForspMeta.Choice

/-! # A request followed by a quoted value -/

@[expose] public section
namespace Silmaril.Calculi.ForspElgot.Examples

open Forsp ForspMeta

abbrev A := Carriers.lists String Nat Unit Nat

/-- The guest primitive can reply, refuse after changing the world, or block. -/
def guest (enabled : Bool) : Interpretation A SetM :=
  ⟨Choice.lang, relational (Choice.spec enabled)⟩

def askThenQuote : A.Value := .list [.sym "ask", .sym "quote", .data 42]

def initial (stack : List A.Value) : A.Store := { Choice.program.store with stack }

end Silmaril.Calculi.ForspElgot.Examples

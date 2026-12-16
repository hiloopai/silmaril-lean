module

public import Silmaril.Dwarf.Location.Pieces.Selection.Defs
public import Silmaril.Dwarf.Location.ByteLists.Defs

/-! # Typed, conditional and composite DWARF locals -/

@[expose] public section

namespace Silmaril.Dwarf.Location.Pieces

/-- Resolve a packed list once. Its expression blocks are interpreted on
demand by checkAtPC, so an unsupported inactive expression is never certified. -/
def readList (ctx : Context) (src : Wire.Cursor) (ref : ListRef) (initial : Option Nat) :
    Except DecodeError Locals := do
  let l ← ByteLists.lookup ctx src ref
  let bs ← ByteLists.resolveRows ctx initial l.list.rows
  return ⟨ctx, bs, l.list.fallback⟩

def FromList (ctx : Context) (src : Wire.Cursor) (ref : ListRef) (initial : Option Nat)
    (ls : Locals) : Prop :=
  ls.ctx = ctx ∧ ∃ l, ByteLists.Referenced ctx src ref l ∧
    ByteLists.Rows ctx initial l.list.rows ls.entries ∧ ls.fallback = l.list.fallback

/-- Joint truth on all reachable live states supplied by the client. -/
def Corresponds {State : Type} (live : State → Prop) (machine : State → Machine)
    (base : State → Nat) (expected : State → Expected) (scope : List Span)
    (frames : Locations) (ls : Locals) (fuel : Nat) : Prop :=
  ∀ s, live s → AtPC ls frames scope (machine s) (base s) fuel (expected s)

end Silmaril.Dwarf.Location.Pieces

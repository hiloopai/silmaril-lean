module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Classes.Resolution.Bound.Defs

/-! # Canonical instance registrations of each class -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Elaboration (Key)

def Note.registration? : Note → Option (Key × Profile)
  | .factory k p _ => some (k, p)
  | _ => none

/-- Read the newest keys and profiles first, ignoring override warnings. -/
def registrations (ns : List Note) (c : Class) :=
  (ns.filterMap Note.registration?).filter (fun p => decide (p.2.cls = c))

end Silmaril.Logic.Lem.Classes.Adapter

module

public import Silmaril.Logic.ACL2.Standard.BitSelection.Defs
public import Silmaril.Logic.ACL2.Standard.Pure.Defs
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields

open Standard Object

abbrev Call (arity : Nat) := (Fin arity → Object) → Object

/-- WP, SMEP, SMAP, AC, NXE, implicit supervisor access, R-W-X and CPL in source order. -/
abbrev Control := Fin 8 → Object

def fixEntry (entry : Object) : Object := loghead (integer 64) entry

def field (width low : Int) (entry : Object) : Object :=
  (fixEntry entry).partSelectWidthLow (integer width) (integer low)

def tableBase (entry : Object) : Object := (field 40 12 entry).ash (integer 12)

/-- The input state is forwarded to the source permission call. -/
def permission (check : Call 15) (linear entry state : Object) (ctrl : Control) : Object :=
  check ![integer 3, linear, entry, field 1 2 entry, field 1 1 entry, field 1 63 entry,
    ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, state]

/-- Project through the next call. The caller supplies the result for the omitted fault branch. -/
def advance (walk : Call 14) (linear entry result fault : Object) (ctrl : Control) : Object :=
  if (integer 0).mvNth result = nil then
    walk ![linear, tableBase entry, field 1 2 entry, field 1 1 entry, field 1 63 entry,
      ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, (integer 2).mvNth result]
  else fault

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields

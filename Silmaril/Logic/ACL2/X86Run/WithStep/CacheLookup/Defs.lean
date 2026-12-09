module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup

open Standard Object Status

/-- The logical HONS-ASSOC-EQUAL returns the first matching cons entry.
Atomic entries are skipped, and an atomic tail ends the search. -/
def honsAssocEqual (key : Object) : Object → Object
  | .cons entry tail =>
    if entry.consp && decide (key = entry.car) then entry else honsAssocEqual key tail
  | _ => nil

def readCache (state : Object) : Object :=
  persistentRead Tlb.layout.marker nil state

/-- CDR preserves a stored zero and gives NIL for a missing entry. -/
def lookup (key cache : Object) : Object :=
  (honsAssocEqual key cache).cdr

/-- The translation supplies the key and the result of its remaining miss path. -/
def selectResult (linear key state miss : Object) : Object :=
  CachedAddressResult.selectResult linear (lookup key (readCache state)) state miss

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup

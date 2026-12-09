module

public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult

open Standard Object Status

def cachedAddress (linear entry : Object) : Object :=
  Rip.logapp (integer 12) linear entry

/-- After lookup, the source pairs the cached address with the original state.
The remaining translation result is supplied at the NIL-entry branch. -/
def selectResult (linear entry state miss : Object) : Object :=
  if entry = nil then miss else ofList [nil, cachedAddress linear entry, state]

end Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult

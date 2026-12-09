module

public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Check
public import Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate

open Standard Object Status

def signed64 (value : Object) : Object := Rip.logext (integer 64) value

/-- The translated mode-zero branch selects the base MSR for FS or GS. -/
def boundsAt64 (segment state : Object) : Object :=
  let base :=
    if segment = integer 4 then OperationMode.msr (integer 1) state
    else if segment = integer 5 then OperationMode.msr (integer 2) state
    else integer 0
  ofList [base, integer 0, integer 0]

/-- The bounds argument supplies just the result of the selected source call.
The ordinary segment path preserves the effective-address object. -/
def candidateFromBounds (effective segment bounds : Object) : Object :=
  if segment = integer 4 ∨ segment = integer 5 then
    signed64 (((integer 0).mvNth bounds).binaryAdd (Timestamp.narrow effective))
  else effective

def candidate (effective segment state : Object) : Object :=
  candidateFromBounds effective segment (boundsAt64 segment state)

end Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate

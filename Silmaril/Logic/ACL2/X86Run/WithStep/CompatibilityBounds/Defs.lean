module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds

open Standard Object

def segmentBaseKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))

def segmentBase (index state : Object) : Object :=
  Status.persistentRead segmentBaseKey index state

def descriptorDB (attributes : Object) : Object := fixedWidthProjection 16 1 10 attributes

def descriptorE (attributes : Object) : Object := fixedWidthProjection 16 1 2 attributes

/-- Compatibility mode returns the base, lower bound, and upper bound in that order.
The comparisons and narrowing use the logical ACL2 primitives. -/
def boundsAtCompatibility (segment state : Object) : Object :=
  let base := loghead (integer 64) (segmentBase segment state)
  let limit := loghead (integer 32) (AddIp.segmentLimit segment state)
  let attr := loghead (integer 16) (AddressSize.segmentAttribute segment state)
  let db := if segment.equal (integer 1) = nil then descriptorDB attr else AddressSize.descriptorD attr
  let e := if segment.equal (integer 1) = nil then descriptorE attr else integer 0
  let lower := if e.equal (integer 1) = nil then integer 0 else (integer 1).binaryAdd limit
  let upper := if e.equal (integer 1) = nil then limit
    else if db.equal (integer 1) = nil then integer 65535 else integer 4294967295
  ofList [ReadIp.n32 base, lower, upper]

def bounds (mode segment state : Object) : Object :=
  if mode.eql (integer 0) = nil then
    if mode.eql (integer 1) = nil then ofList [integer 0, integer 0, integer 0]
    else boundsAtCompatibility segment state
  else LongModeCandidate.boundsAt64 segment state

/-- The compatibility branch after the source's null-selector test succeeds. -/
def continueAtCompatibility (address segment size state : Object) : Object :=
  SegmentInterval.finish (boundsAtCompatibility segment state) address segment size

/-- Compose the checked address paths with a supplied mode-zero canonical-result function.
The supplied function receives the candidate selected by the translated mode-zero branch. -/
def addressWithFinalizer (finalize : Object → Object)
    (mode address segment size state : Object) : Object :=
  AddressModeDispatch.dispatch mode segment state
    (finalize (LongModeCandidate.candidate address segment state))
    (continueAtCompatibility address segment size state)

end Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds

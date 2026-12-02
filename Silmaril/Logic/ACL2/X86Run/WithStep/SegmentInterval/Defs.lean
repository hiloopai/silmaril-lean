module

public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval

open Standard Object

def limitTag : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide))

/-- A segment range check tests the final byte before truncating the linear address. -/
def contains (lower upper address size : Object) : Bool :=
  let last := address.binaryAdd (size.binaryAdd (integer (-1)))
  decide (address.less lower = nil) && decide (upper.less last = nil)

/-- Complete the compatibility-mode address calculation with the supplied
ACL2 bounds result, using the three translated multiple-value slots. -/
def finish (bounds address segment size : Object) : Object :=
  let base := (integer 0).mvNth bounds
  let lower := (integer 1).mvNth bounds
  let upper := (integer 2).mvNth bounds
  if contains lower upper address size then
    ofList [nil, ReadIp.n32 (base.binaryAdd address)]
  else
    ofList [ofList [limitTag, ofList [segment, address, lower, upper]], integer 0]

end Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval

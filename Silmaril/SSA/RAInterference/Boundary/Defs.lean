module

public import Silmaril.SSA.RAInterference.Thms
public import Silmaril.SSA.RARelease.Boundary.Thms

/-! An interrupted two-key example for the original RA order of
Neel Krishnaswami, *ssa-v2*, §9.5. -/

@[expose] public section

namespace SSA.RAInterference.Boundary

open RADKL RARelease.Sequence RARelease.Boundary

/-- Return the value sent to the second location. -/
def cache : Prog 2 Bool Bool := .get 0 fun b => .put 1 b (.ret b)

/-- Read the source again after the release. -/
def reload : Prog 2 Bool Bool := .get 0 fun b => .put 1 b (.get 0 .ret)

noncomputable def opening : Mem 2 Bool :=
  letI := Classical.decEq (Msg 2 Bool)
  {base 0, base 1}

/-- The release sends false while publishing the later key-0 timestamp. -/
def sent : Msg 2 Bool := ⟨1, false, 0, fun _ => 1⟩

/-- Key 0 receives the true message at time 1 between the two transitions. -/
noncomputable def interrupted : Trace 2 Bool :=
  ⟨(base 0).view, [(opening, opening), (heap, extend heap sent)], sent.view⟩

/-- Acquire and forget the payload before returning false. -/
def discard : Prog 2 Bool Bool := .get 0 (fun _ => .ret false)

def skip : Prog 2 Bool Bool := .ret false

end SSA.RAInterference.Boundary

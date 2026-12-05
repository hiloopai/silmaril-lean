module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Defs
public import Silmaril.Cerberus.Core.SeqReach.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper
open Core Core.Dynamics

/-- Instantiate the selected weak sequence for Dynamics. Only the pure
expression type payloads change: every annotation, symbol and action field is
retained, including both occurrences of the pointer key. -/
def Shape.innerDynamics (s : Shape) : EE :=
  let l := s.load
  .mk l.bodyAnn (.wseq l.pattern
    (.mk l.pureAnn (.pure (.mk l.globalAnn () (.sym l.globalRef))))
    (.mk l.loadAnn (.action (.mk .pos (.mk l.actionLoc () (.load
      (.mk l.ctypeAnn () (.val (.ctype (intType l.objectAnn))))
      (.mk l.pointerAnn () (.sym l.pointer)) .na))))))

/-- This instance comes from the selected syntax, not from the fixture's
chosen keys, empty annotations or a whole-file erasure function. -/
def Shape.dynamics (s : Shape) : EE := s.control.body s.innerDynamics () () ()

def Shape.labels (s : Shape) : Labels := Map.ofList (saves s.dynamics).reverse

def Shape.returnFrames (s : Shape) (env : Env) (caller : List Frame) : List Frame :=
  let c := s.control
  .strongBind (discard c.ann.epilogueDiscard) (c.epilogue ()) env ::
  .strongBind (discard c.ann.procedureDiscard) (c.save ()) env ::
  .procedureReturn s.labels :: caller

/-- State at the resolved load application, with the original environment
still in the strong frames and the procedure's actual label table installed. -/
def Shape.loadState (s : Shape) (env : Env) (caller : List Frame)
    (m : Mem.Concrete.State) (ptr : Mem.Concrete.Pointer) : State :=
  ⟨.apply (.memory .load) [.ctype (intType s.load.objectAnn), .object (.pointer ptr)],
    .bound :: .strongBind s.control.resultPattern (s.control.transfer () ()) env :: s.returnFrames env caller, m⟩

/-- Exactly the location-update test on a focused effect expression. Other
annotations need not be empty. Non-library locations different from the
current location are outside the constant-location reachability slice. -/
def locationStable (ann : List Annot) (m : Mem.Concrete.State) : Bool :=
  (Core.SeqReach.focusMemory ann m).currentLocation == m.currentLocation

def Shape.returnLocations (s : Shape) (m : Mem.Concrete.State) : Bool :=
  locationStable s.control.ann.transfer m && locationStable s.control.ann.savedBody m

/-- Pointer used by the checked inner staged input. This does not assert
that the concrete memory at it contains the staged model's integer. -/
def Prepared.pointer {file : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Prepared file converter fn o env) : Mem.Concrete.Pointer :=
  .allocated p.inner.resolved.provenance p.inner.resolved.address.index

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper

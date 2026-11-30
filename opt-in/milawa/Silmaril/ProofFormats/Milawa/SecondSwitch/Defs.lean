module

public import Silmaril.Logic.Milawa.SecondSwitch.Defs
public import Silmaril.ProofFormats.Milawa.FirstSwitch.Defs
public import Silmaril.ProofFormats.Milawa.Level3.Defs

public section

namespace Silmaril.Milawa.Wire

open FirstSwitch (RawCommand)

/-- Validate the actual source DEFINE header before its regular Level 2 admission. -/
def checkLevel3DefinitionRecord (index : Nat) (header : Object) (path : Option String) :
    Except String Unit := do
  if let some pin := SecondSwitch.definitionPins.find? (fun pin => pin.index == index) then
    if header != pin.header || path != some pin.path then
      throw s!"Level 3 DEFINE differs from the pinned {pin.name} record"

private def requireRejection {α : Type} (result : Except String α) (expected : String) :
    Except String Unit :=
  match result with
  | .error message => if message = expected then .ok () else .error message
  | .ok _ => .error "second-switch negative control unexpectedly accepted"

/-- Replay the original two-record tail and controls from the live 5,656 state.
The control runs against both checkers on the same decoded appeal. -/
def secondSwitchTail (prior : FirstSwitch.State) (fidelity switch control : RawCommand)
    (fidelityText controlText : String) : Except String SecondSwitch.Restricted := do
  requireRejection (({ state := prior } : SecondSwitch.Predecessor).install switch)
    "the exact Level 3 fidelity formula has not been verified by Level 2"
  let statement := Level3.reflexivityAxiom
  let expectedHeader := Object.application "VERIFY" [.symbol "REFLEXIVITY-CONTROL", statement.toObject]
  let expectedProof := Object.application "BUILD.REFLEXIVITY" [statement.toObject]
  let (controlProof, controlDag) ← readLevel3Dag controlText false
  if control.header != expectedHeader || control.path != some "Proofs/reflexivity-control.proof" ||
      controlProof != expectedProof then
    throw "expected the exact Level 3 successor control"
  let controlRaw := { control with proof := some controlProof }
  requireRejection (prior.admitDagVerify controlRaw statement controlDag)
    "VERIFY has no checked Level 1 witness"
  let (proof, dag) ← readLevel2Dag fidelityText false
  let verified ← SecondSwitch.verifyFidelity prior { fidelity with proof := some proof } dag
  let successor ← verified.install switch
  let _ ← successor.verify controlRaw statement controlDag
  return successor

end Silmaril.Milawa.Wire

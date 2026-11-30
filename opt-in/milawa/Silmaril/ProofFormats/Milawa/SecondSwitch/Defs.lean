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

/-- Decode the pinned control once for use on both sides of the switch. -/
def readReflexivityControl (raw : RawCommand) (text : String) :
    Except String (RawCommand × Level3.Proof) := do
  let statement := Level3.reflexivityAxiom
  let header := Object.application "VERIFY" [.symbol "REFLEXIVITY-CONTROL", statement.toObject]
  let proof := Object.application "BUILD.REFLEXIVITY" [statement.toObject]
  let (actualProof, dag) ← readLevel3Dag text false
  if raw.header != header || raw.path != some "Proofs/reflexivity-control.proof" || actualProof != proof then
    throw "expected the exact Level 3 successor control"
  return ({ raw with proof := some actualProof }, dag)

/-- Replay the original two-record tail and controls from the live 5,656 state.
The control runs against both checkers on the same decoded appeal. -/
def secondSwitchTail (prior : FirstSwitch.State) (fidelity switch control : RawCommand)
    (fidelityText controlText : String) : Except String SecondSwitch.Restricted := do
  requireRejection (({ state := prior } : SecondSwitch.Predecessor).install switch)
    "the exact Level 3 fidelity formula has not been verified by Level 2"
  let (controlRaw, controlDag) ← readReflexivityControl control controlText
  let statement := Level3.reflexivityAxiom
  requireRejection (prior.admitDagVerify controlRaw statement controlDag.dag)
    "VERIFY has no checked Level 1 witness"
  let (proof, dag) ← readLevel2Dag fidelityText false
  let verified ← SecondSwitch.verifyFidelity prior { fidelity with proof := some proof } dag
  let successor ← verified.install switch
  let _ ← successor.verify controlRaw statement controlDag
  return successor

/-- Replay the active Level 3 verifier or the ordered DEFINE termination roots. -/
def level3DagStep (state : SecondSwitch.Restricted) (header : Object) (path proofText : String) :
    Except String SecondSwitch.Restricted := do
  match header with
  | .cons (.symbol "VERIFY") (.cons (.symbol _) (.cons statement (.symbol "NIL"))) =>
    let (raw, proof) ← readLevel3Dag proofText false
    let history ← state.verify ⟨header, some path, some raw⟩ (← decodeFormula statement) proof
    return ⟨history⟩
  | .cons (.symbol "DEFINE") _ =>
    let .define definition ← decodeStandaloneHistoryEvent header (some .nil)
      | throw "invalid standalone DEFINE"
    let (_, proof) ← readLevel3Dag proofText true
    state.define definition proof
  | _ => throw "unsupported command for the active Level 3 replay"

end Silmaril.Milawa.Wire

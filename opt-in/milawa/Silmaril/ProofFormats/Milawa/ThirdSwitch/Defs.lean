module

public import Silmaril.Logic.Milawa.ThirdSwitch.Defs
public import Silmaril.ProofFormats.Milawa.SecondSwitch.Defs

public section

namespace Silmaril.Milawa.Wire

open FirstSwitch (RawCommand)

def level4Method (name : String) : Except String Method :=
  if Level4.hasMethod name then pure (.unsupported name)
  else if Level4.inDispatcher name then throw s!"unimplemented Level 4 method {name}"
  else level3Method name

def readLevel4Dag := readLevel3DagWith level4Method

def readLevel4DefinitionPins (lines : Array String) :
    Except String (List (String × Admission.DefinitionKey)) := do
  if lines.size != ThirdSwitch.requiredArities.length then
    throw "unexpected number of Level 4 DEFINE pins"
  let definitions ← lines.toList.mapM fun line => do
    let (header, some _) ← readStandaloneCommand line | throw "expected a Level 4 DEFINE path"
    let .define event ← decodeStandaloneHistoryEvent header (some .nil) |
      throw "expected a pinned DEFINE"
    pure (event.name, Admission.DefinitionKey.function event.formals event.rawBody)
  if (definitions.map Prod.fst).Nodup then pure definitions
  else throw "duplicate Level 4 DEFINE pin"

private def requireRejection {α : Type} (result : Except String α) (expected : String) :
    Except String Unit :=
  match result with
  | .error reason => if reason == expected then .ok () else .error reason
  | .ok _ => .error "third-switch negative control unexpectedly accepted"

/-- Consume the original fidelity and SWITCH from the checked 6,821 state.
Both checkers receive the same typed control appeal in the same admitted theory. -/
def thirdSwitchTail (prior : SecondSwitch.Restricted)
    (pins : List (String × Admission.DefinitionKey)) (fidelity switch control : RawCommand)
    (fidelityText controlText : String) : Except String ThirdSwitch.Restricted := do
  requireRejection (({ state := prior } : ThirdSwitch.Predecessor).install switch pins)
    "the exact Level 4 fidelity formula has not been verified by Level 3"
  let (rawFidelity, fidelityProof) ← readLevel3Dag fidelityText false
  let verified ← ThirdSwitch.verifyFidelity prior { fidelity with proof := some rawFidelity }
    fidelityProof
  let arg := Level4.notTerm (.var "X")
  let statement := Formula.pequal arg arg
  let expectedHeader := Object.application "VERIFY"
    [.symbol "STANDARDIZE-NEGATIVE-CONTROL", statement.toObject]
  let expectedAppeal := Object.application "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR" [statement.toObject]
  let (rawProof, controlProof) ← readLevel4Dag controlText false
  if control.header != expectedHeader || control.path != some "Proofs/standardize-negative-control.proof" ||
      rawProof != expectedAppeal then
    throw "expected the exact Level 4 successor control"
  let control := { control with proof := some rawProof }
  requireRejection (verified.state.verify control statement controlProof)
    "VERIFY has no checked Level 1 witness"
  let installed ← verified.install switch pins
  let _ ← installed.verify control statement controlProof
  return installed

end Silmaril.Milawa.Wire

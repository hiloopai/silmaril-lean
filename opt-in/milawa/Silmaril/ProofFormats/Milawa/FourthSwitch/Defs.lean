module

public import Silmaril.Logic.Milawa.FourthSwitch.Defs
public import Silmaril.ProofFormats.Milawa.ThirdSwitch.Defs

public section

namespace Silmaril.Milawa.Wire

open FirstSwitch (RawCommand)

private def level5Head (tag : String) (raw : Object) :
    Except String (Method × Option Substitution × Level3.Extra) := do
  if !Level5.inDispatcher tag then level4Head tag raw
  else if !Level5.hasMethod tag then throw s!"unimplemented Level 5 method {tag}"
  else if (Level5.Lambda.variant tag).isSome then
    let some [rawFormals, rawBody] := raw.properList | throw "expected lambda formals and body"
    let some items := rawFormals.properList | throw "improper lambda formal list"
    let formals ← items.mapM fun
      | .symbol name => if variableName name then pure name else throw "invalid lambda formal"
      | _ => throw "invalid lambda formal"
    return (.unsupported tag, none, .lambdaArgs formals (← decodeTerm rawBody))
  else level3Head (fun name => pure (.unsupported name)) tag raw

def readLevel5Dag (text : String) (proofList : Bool) : Except String (Object × Level3.Proof) := do
  let (raw, dag, extras) ← readDagWithPayload level5Head text proofList
  return (raw, ⟨dag, extras⟩)

def readLevel5DefinitionPins (lines : Array String) :
    Except String (List (String × Admission.DefinitionKey)) := do
  if lines.size != FourthSwitch.requiredArities.length then
    throw "unexpected number of Level 5 DEFINE pins"
  let definitions ← lines.toList.mapM fun line => do
    let (header, some _) ← readStandaloneCommand line | throw "expected a Level 5 DEFINE path"
    let .define event ← decodeStandaloneHistoryEvent header (some .nil) |
      throw "expected a pinned DEFINE"
    pure (event.name, Admission.DefinitionKey.function event.formals event.rawBody)
  if (definitions.map Prod.fst).Nodup then pure definitions
  else throw "duplicate Level 5 DEFINE pin"

private def requireRejection {α : Type} (result : Except String α) (expected : String) :
    Except String Unit :=
  match result with
  | .error reason => if reason == expected then .ok () else .error reason
  | .ok _ => .error "fourth-switch negative control unexpectedly accepted"

def nullaryLambdaStatement : Formula :=
  let term := Term.lambdaApp [] Level4.trueTerm .nil
  .pequal term term

def readNullaryLambdaControl (control : RawCommand) (text : String) :
    Except String (RawCommand × Level3.Proof) := do
  let claim := nullaryLambdaStatement.toObject
  let expectedHeader := Object.application "VERIFY" [.symbol "NULLARY-LAMBDA-CONGRUENCE-CONTROL", claim]
  let expectedAppeal := Object.application "BUILD.LAMBDA-PEQUAL-BY-ARGS"
    [claim, .nil, .list [.nil, Level4.trueTerm.toObject]]
  let (rawProof, proof) ← readLevel5Dag text false
  if control.header != expectedHeader ||
      control.path != some "Proofs/nullary-lambda-congruence-control.proof" ||
      rawProof != expectedAppeal then
    throw "expected the exact Level 5 successor control"
  return ({ control with proof := some rawProof }, proof)

/-- Compare the two active checkers on one exact typed appeal in the same
post-fidelity context. The installation itself changes only the checker. -/
def fourthSwitchTail (prior : ThirdSwitch.Restricted)
    (pins : List (String × Admission.DefinitionKey)) (fidelity switch control : RawCommand)
    (fidelityText controlText : String) : Except String FourthSwitch.Restricted := do
  requireRejection (({ state := prior } : FourthSwitch.Predecessor).install switch pins)
    "the exact Level 5 fidelity formula has not been verified by Level 4"
  let (rawFidelity, fidelityProof) ← readLevel4Dag fidelityText false
  let verified ← FourthSwitch.verifyFidelity prior { fidelity with proof := some rawFidelity }
    fidelityProof
  let (control, controlProof) ← readNullaryLambdaControl control controlText
  let statement := nullaryLambdaStatement
  requireRejection (verified.state.verify control statement controlProof)
    "VERIFY has no checked Level 1 witness"
  let installed ← verified.install switch pins
  let _ ← installed.verify control statement controlProof
  return installed

end Silmaril.Milawa.Wire

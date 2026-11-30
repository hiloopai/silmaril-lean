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

private def decodeTermPrefix : Object → Except String (List Term)
  | .cons head rest => return (← decodeTerm head) :: (← decodeTermPrefix rest)
  | _ => pure []

private def decodeRewriteHyp : Object → Except String Term
  | .cons (.cons term (.symbol mode)) (.cons (.symbol flag) (.nat _)) =>
    if ["NIL", "WEAK", "STRONG"].contains mode && ["NIL", "T"].contains flag then decodeTerm term
    else throw "invalid rewrite hypothesis mode or limit flag"
  | _ => throw "invalid rewrite hypothesis"

private def decodeRewriteHyps : Object → Except String (List Term)
  | .cons head rest => return (← decodeRewriteHyp head) :: (← decodeRewriteHyps rest)
  | _ => pure []

private def decodeRewriteRule : Object → Except String RewriteRule
  | .cons (.cons (.cons (.symbol _) (.symbol _)) (.cons hyps (.symbol equiv)))
      (.cons (.cons lhs rhs) (.cons restrictions critical)) => do
    if !functionName equiv then throw "invalid rewrite equivalence"
    return ⟨← decodeRewriteHyps hyps, equiv, ← decodeTerm lhs, ← decodeTerm rhs,
      ← decodeTermPrefix restrictions, ← decodeTermPrefix critical⟩
  | _ => throw "invalid rewrite rule aggregate"

private def decodeRewriteSigma : Object → Except String Substitution
  | .cons (.cons (.symbol name) value) rest => do
    if !variableName name then throw "invalid rewrite substitution key"
    return (name, ← decodeTerm value) :: (← decodeRewriteSigma rest)
  | .cons _ _ => throw "invalid rewrite substitution pair"
  | _ => pure []

private def level4Head (tag : String) (raw : Object) :
    Except String (Method × Option Substitution × Level3.Extra) := do
  match Level4.Rewrite.variant tag with
  | some false =>
    let some [rule, sigma] := raw.properList | throw "expected rewrite rule and substitution"
    return (.unsupported tag, none, .rewrite ⟨none, ← decodeRewriteRule rule, ← decodeRewriteSigma sigma⟩)
  | some true =>
    let some [common, rule, sigma] := raw.properList | throw "expected disjunct, rewrite rule and substitution"
    return (.unsupported tag, none, .rewrite ⟨some (← decodeFormula common),
      ← decodeRewriteRule rule, ← decodeRewriteSigma sigma⟩)
  | none => level3Head level4Method tag raw

def readLevel4Dag (text : String) (proofList : Bool) : Except String (Object × Level3.Proof) := do
  let (raw, dag, extras) ← readDagWithPayload level4Head text proofList
  return (raw, ⟨dag, extras⟩)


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

def standardizeNegativeStatement : Formula :=
  let term := Level4.notTerm (.var "X")
  .pequal term term

/-- Decode the pinned Level 4 control once for both native checkers. -/
def readStandardizeNegativeControl (control : RawCommand) (text : String) :
    Except String (RawCommand × Level3.Proof) := do
  let claim := standardizeNegativeStatement.toObject
  let header := Object.application "VERIFY" [.symbol "STANDARDIZE-NEGATIVE-CONTROL", claim]
  let appeal := Object.application "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR" [claim]
  let (raw, proof) ← readLevel4Dag text false
  if control.header != header || control.path != some "Proofs/standardize-negative-control.proof" || raw != appeal then
    throw "expected the exact Level 4 successor control"
  return ({ control with proof := some raw }, proof)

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
  let (control, controlProof) ← readStandardizeNegativeControl control controlText
  let statement := standardizeNegativeStatement
  requireRejection (verified.state.verify control statement controlProof)
    "VERIFY has no checked Level 1 witness"
  let installed ← verified.install switch pins
  let _ ← installed.verify control statement controlProof
  return installed


/-- Replay the original Level 5 source suffix while Level 4 remains active. -/
def level4DagStep (state : ThirdSwitch.Restricted) (index : Nat)
    (header : Object) (path proofText : String) : Except String ThirdSwitch.Restricted := do
  if index < 6824 || index > 8098 then throw "expected a Level 5 predecessor record"
  if index == 8098 then
    let (raw, proof) ← readLevel4Dag proofText false
    return ⟨← state.verifyLevel5Fidelity ⟨header, some path, some raw⟩ proof⟩
  match header with
  | .cons (.symbol "VERIFY") (.cons (.symbol _) (.cons statement (.symbol "NIL"))) =>
    let (raw, proof) ← readLevel4Dag proofText false
    return ⟨← state.verify ⟨header, some path, some raw⟩ (← decodeFormula statement) proof⟩
  | .cons (.symbol "DEFINE") _ =>
    let .define definition ← decodeStandaloneHistoryEvent header (some .nil)
      | throw "invalid standalone DEFINE"
    let (_, proof) ← readLevel4Dag proofText true
    state.define definition proof
  | _ => throw "unsupported command for the active Level 4 replay"

end Silmaril.Milawa.Wire

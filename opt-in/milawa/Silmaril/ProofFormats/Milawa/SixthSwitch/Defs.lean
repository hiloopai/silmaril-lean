module

public import Silmaril.Logic.Milawa.SixthSwitch.Defs
public import Silmaril.ProofFormats.Milawa.FifthSwitch.Defs

public section

namespace Silmaril.Milawa.Wire

open FirstSwitch (RawCommand)

private def level7Head (tag : String) (raw : Object) :
    Except String (Method × Option Substitution × (Level6.Extra × Option Level7.Split)) := do
  if tag == Level7.split then
    let some [lift, .nat liftLimit, .nat splitLimit, rawClause] := raw.properList |
      throw "expected lift flag, natural lift and split limits, and clause"
    let some items := rawClause.properList | throw "improper split clause"
    let clause ← items.mapM decodeTerm
    let payload : Level7.Split := ⟨lift != .nil, liftLimit, splitLimit, clause⟩
    return (.unsupported tag, none, { prior := .none }, some payload)
  else
    let (method, sigma, extra) ← level6Head true tag raw
    return (method, sigma, extra, none)

def readLevel7Dag (text : String) (recipes : List Level6.Native.Recipes := []) :
    Except String (Object × Level7.Proof) := do
  let (raw, dag, extras) ← readDagWithPayload level7Head text false
  return (raw, ⟨{ dag, extras := extras.map Prod.fst, recipes }, extras.map Prod.snd⟩)

def readLevel7DefinitionPins (lines : Array String) :
    Except String (List (String × Admission.DefinitionKey)) := do
  if lines.size != SixthSwitch.requiredArities.length then
    throw "unexpected number of Level 7 DEFINE pins"
  let pins ← lines.toList.mapM fun line => do
    let (header, some _) ← readStandaloneCommand line | throw "expected a pinned DEFINE path"
    let .define event ← decodeStandaloneHistoryEvent header (some .nil) | throw "expected a pinned DEFINE"
    pure (event.name, Admission.DefinitionKey.function event.formals event.rawBody)
  if (pins.map Prod.fst).Nodup then pure pins else throw "duplicate Level 7 DEFINE pin"

def splitControlPath : String := "Proofs/split-control.proof"
def splitControlFormula : Formula := Level5.ClauseUpdate.literal Level4.trueTerm
def splitControlHeader : Object :=
  .application "VERIFY" [.symbol "SPLIT-CONTROL", splitControlFormula.toObject]
def splitControlAppeal : Object :=
  .application Level7.split [splitControlFormula.toObject, .nil,
    .list [.nil, .nat 0, .nat 0, .list [Level4.trueTerm.toObject]]]

private def requireRejection {α : Type} (result : Except String α) (expected : String) :
    Except String Unit :=
  match result with
  | .error reason => if reason == expected then .ok () else .error reason
  | .ok _ => .error "sixth-switch negative control unexpectedly accepted"

/-- The omission case uses the live pre-fidelity state. Both checker versions
see the identical control appeal in the live post-fidelity context. -/
def sixthSwitchTail (prior : FifthSwitch.Restricted)
    (pins : List (String × Admission.DefinitionKey)) (fidelity switch control : RawCommand)
    (fidelityText controlText : String) (recipes : List Level6.Native.Recipes) :
    Except String SixthSwitch.Restricted := do
  if SixthSwitch.fidelityFormula ∈ prior.history.context.theorems then
    throw "Level 7 fidelity already present before its source VERIFY"
  requireRejection (({ state := prior } : SixthSwitch.Predecessor).install switch pins)
    "the exact Level 7 fidelity formula has not been verified by Level 6"
  let (raw, fidelityProof) ← readLevel6WithRecipes fidelityText false recipes
  let verified ← SixthSwitch.verifyFidelity prior { fidelity with proof := some raw } fidelityProof
  let (rawControl, proof) ← readLevel7Dag controlText
  if control.header != splitControlHeader || control.path != some splitControlPath ||
      rawControl != splitControlAppeal then
    throw "expected the exact Level 7 successor control"
  requireRejection (readLevel6Dag controlText) s!"unsupported appeal method {Level7.split}"
  let control := { control with proof := some rawControl }
  requireRejection (verified.state.verify control splitControlFormula proof.inherited)
    "VERIFY has no checked Level 1 witness"
  let installed ← verified.install switch pins
  let _ ← installed.verify control splitControlFormula proof
  return installed

end Silmaril.Milawa.Wire

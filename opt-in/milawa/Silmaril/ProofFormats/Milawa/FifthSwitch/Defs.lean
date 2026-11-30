module

public import Silmaril.Logic.Milawa.FifthSwitch.Defs
public import Silmaril.ProofFormats.Milawa.FourthSwitch.Defs

public section

namespace Silmaril.Milawa.Wire

open FirstSwitch (RawCommand)

-- The source term-list and splitter inspect the cons spine. An atomic tail
-- contributes no element, while each cons head still has to decode as a term.
private def decodeSplitClause : Object → Except String (List Term)
  | .cons value rest => return (← decodeTerm value) :: (← decodeSplitClause rest)
  | _ => pure []

private def level6Head (tag : String) (raw : Object) :
    Except String (Method × Option Substitution × Level6.Extra) := do
  if tag == Level6.simpleSplit then
    return (.unsupported tag, none, ⟨.none, some (← decodeSplitClause raw)⟩)
  else if Level6.dispatcher.contains tag then
    throw s!"unimplemented Level 6 method {tag}"
  else
    let (method, sigma, extra) ← level5Head tag raw
    return (method, sigma, ⟨extra, none⟩)

def readLevel6Dag (text : String) : Except String (Object × Level6.Proof) := do
  let (raw, dag, extras) ← readDagWithPayload level6Head text false
  return (raw, ⟨dag, extras⟩)

def readLevel6DefinitionPins (lines : Array String) :
    Except String (List (String × Admission.DefinitionKey)) := do
  if lines.size != FifthSwitch.requiredArities.length then
    throw "unexpected number of Level 6 DEFINE pins"
  let definitions ← lines.toList.mapM fun line => do
    let (header, some _) ← readStandaloneCommand line | throw "expected a Level 6 DEFINE path"
    let .define event ← decodeStandaloneHistoryEvent header (some .nil) |
      throw "expected a pinned DEFINE"
    pure (event.name, Admission.DefinitionKey.function event.formals event.rawBody)
  if (definitions.map Prod.fst).Nodup then pure definitions
  else throw "duplicate Level 6 DEFINE pin"

private def requireRejection {α : Type} (result : Except String α) (expected : String) :
    Except String Unit :=
  match result with
  | .error reason => if reason == expected then .ok () else .error reason
  | .ok _ => .error "fifth-switch negative control unexpectedly accepted"

def simpleSplitControlPath : String := "Proofs/simple-split-control.proof"

def simpleSplitControlFormula : Formula := Level5.ClauseUpdate.literal Level4.trueTerm

def simpleSplitControlHeader : Object :=
  .application "VERIFY" [.symbol "SIMPLE-SPLIT-CONTROL", simpleSplitControlFormula.toObject]

def simpleSplitControlAppeal : Object :=
  let child := Object.application "CLAUSE.OBVIOUS-TERM-BLDR" [simpleSplitControlFormula.toObject]
  .application Level6.simpleSplit
    [simpleSplitControlFormula.toObject, .list [child], .list [Level4.trueTerm.toObject]]

/-- Both sides see the same raw appeal and exact post-fidelity context. The
control is ephemeral, and the installation preserves the admitted history. -/
def fifthSwitchTail (prior : FourthSwitch.Restricted)
    (pins : List (String × Admission.DefinitionKey)) (fidelity switch control : RawCommand)
    (fidelityText controlText : String) : Except String FifthSwitch.Restricted := do
  requireRejection (({ state := prior } : FifthSwitch.Predecessor).install switch pins)
    "the exact Level 6 fidelity formula has not been verified by Level 5"
  let (rawFidelity, fidelityProof) ← readLevel5Dag fidelityText false
  let verified ← FifthSwitch.verifyFidelity prior { fidelity with proof := some rawFidelity }
    fidelityProof
  let (rawProof, controlProof) ← readLevel6Dag controlText
  if control.header != simpleSplitControlHeader ||
      control.path != some simpleSplitControlPath || rawProof != simpleSplitControlAppeal then
    throw "expected the exact Level 6 successor control"
  requireRejection (readLevel5Dag controlText false)
    s!"unsupported appeal method {Level6.simpleSplit}"
  let control := { control with proof := some rawProof }
  -- Carry only inherited payloads to test the old graph dispatch as well.
  -- In particular the exact Level 6 root tag remains in the graph.
  let inherited : Level3.Proof := ⟨controlProof.dag, controlProof.extras.map Level6.Extra.prior⟩
  requireRejection (verified.state.verify control simpleSplitControlFormula inherited)
    "VERIFY has no checked Level 1 witness"
  let installed ← verified.install switch pins
  let _ ← installed.verify control simpleSplitControlFormula controlProof
  return installed

end Silmaril.Milawa.Wire

module

public import Silmaril.Logic.Milawa.SixthSwitch.Source.Defs
public import Silmaril.Logic.Milawa.FifthSwitch.Defs
public import Silmaril.Logic.Milawa.Level7.Blocks.Defs

public section

namespace Silmaril.Milawa.SixthSwitch

open FirstSwitch (RawCommand)

def fidelityFormula : Formula := Staged.fidelity candidate
def fidelityPath : String := "Proofs/level7/thm-install-new-proofp-level7.proofp.proof"
def fidelityHeader : Object :=
  .application "VERIFY" [.symbol "INSTALL-NEW-PROOFP-LEVEL7.PROOFP", fidelityFormula.toObject]
def switchCommand : RawCommand := ⟨.application "SWITCH" [.symbol candidate], none, none⟩

@[expose] def checkFidelity (prior : FifthSwitch.Restricted) (raw : RawCommand) (proof : Level6.Proof) :
    Except String Admission.State :=
  if raw.header = fidelityHeader ∧ raw.path = some fidelityPath then
    prior.verify raw fidelityFormula proof
  else .error "expected the exact Level 7 fidelity VERIFY"

/-- This receipt requires checking the literal fidelity proof with the
active Level 6 verifier and producing the history attached to the receipt. -/
structure Fidelity (state : FifthSwitch.Restricted) : Type where
  checked : ∃ before : FifthSwitch.Restricted, ∃ raw proof,
    checkFidelity before raw proof = .ok state.history

structure Predecessor where
  state : FifthSwitch.Restricted
  fidelity : Option (Fidelity state) := none

def verifyFidelity (prior : FifthSwitch.Restricted) (raw : RawCommand) (proof : Level6.Proof) :
    Except String Predecessor :=
  match checked : checkFidelity prior raw proof with
  | .ok after => .ok ⟨⟨after⟩, some ⟨⟨prior, raw, proof, checked⟩⟩⟩
  | .error reason => .error reason

/-- The native scalar split slice and the checked Level 6 fallback. -/
structure Restricted where
  history : Admission.State

@[expose] def Predecessor.install (prior : Predecessor) (raw : RawCommand)
    (pins : List (String × Admission.DefinitionKey)) : Except String Restricted :=
  if raw != switchCommand then .error "expected the exact Level 7 SWITCH record"
  else if !hasPinnedBodies pins prior.state.history then .error "Level 7 checker definitions differ"
  else if !(prior.fidelity.isSome && decide (fidelityFormula ∈ prior.state.history.context.theorems)) then
    .error "the exact Level 7 fidelity formula has not been verified by Level 6"
  else if !wrapperGate prior.state.history.context then .error "Level 7 wrapper hypotheses differ"
  else .ok ⟨prior.state.history⟩

@[expose] def checkGraph (ctx : Context) (proof : Level7.Proof) :
    Option Level7.Blocks.Recipes → Option (List Formula)
  | none => Level7.check ctx proof
  | some recipes => Level7.Blocks.check ctx proof recipes

@[expose] def Restricted.verify (state : Restricted) (raw : RawCommand) (statement : Formula)
    (proof : Level7.Proof) (recipes : Option Level7.Blocks.Recipes := none) : Except String Admission.State :=
  let ctx := state.history.context
  if !raw.exactConclusion then .error "VERIFY raw conclusion differs from the statement"
  else if !statement.wellFormed (Admission.arity ctx) then .error "VERIFY statement has invalid syntax or arity"
  else if !wrapperGate ctx then .error "Level 7 wrapper hypotheses differ"
  else if checkGraph ctx proof recipes ≠ some [statement] then .error "VERIFY has no checked Level 1 witness"
  else
    let theorems := Admission.insertFormula statement ctx.theorems
    .ok { state.history with context := { ctx with theorems } }

/-- Termination roots are checked in the exact temporary arity extension. -/
@[expose] def Restricted.define (state : Restricted) (definition : Admission.DefineEvent)
    (proof : Level7.Proof) (recipes : Option Level7.Blocks.Recipes := none) : Except String Restricted := do
  let some claims := proof.inherited.dag.claims | throw "invalid termination proof graph root"
  let history ← definition.admitWith state.history claims fun ctx =>
    wrapperGate ctx && checkGraph ctx proof recipes == some claims
  return ⟨history⟩

end Silmaril.Milawa.SixthSwitch

module

public import Silmaril.Logic.Milawa.FourthSwitch.Source.Defs
public import Silmaril.Logic.Milawa.ThirdSwitch.Defs

public section

namespace Silmaril.Milawa.FourthSwitch

open FirstSwitch (RawCommand)

def switchCommand : RawCommand := ⟨.application "SWITCH" [.symbol candidate], none, none⟩

/-- A receipt records admission of the exact VERIFY by the active Level 4 checker. -/
structure Fidelity (state : ThirdSwitch.Restricted) : Type where
  checked : ∃ before : ThirdSwitch.Restricted, ∃ raw proof,
    before.verifyLevel5Fidelity raw proof = .ok state.history

structure Predecessor where
  state : ThirdSwitch.Restricted
  fidelity : Option (Fidelity state) := none

@[expose] def verifyFidelity (prior : ThirdSwitch.Restricted) (raw : RawCommand) (proof : Level3.Proof) :
    Except String Predecessor :=
  match checked : prior.verifyLevel5Fidelity raw proof with
  | .ok after => .ok ⟨⟨after⟩, some ⟨⟨prior, raw, proof, checked⟩⟩⟩
  | .error reason => .error reason

/-- Restricted Level 5 native dispatch with the checked Level 4 fallback. -/
structure Restricted where
  history : Admission.State

@[expose] def Predecessor.install (prior : Predecessor) (raw : RawCommand)
    (expected : List (String × Admission.DefinitionKey)) : Except String Restricted :=
  if raw != switchCommand then .error "expected the exact Level 5 SWITCH record"
  else if !hasPinnedBodies expected prior.state.history then .error "Level 5 checker definitions differ"
  else if !(prior.fidelity.isSome &&
      decide (ThirdSwitch.level5Fidelity ∈ prior.state.history.context.theorems)) then
    .error "the exact Level 5 fidelity formula has not been verified by Level 4"
  else if !wrapperGate prior.state.history.context then .error "Level 5 wrapper hypotheses differ"
  else .ok ⟨prior.state.history⟩

@[expose] def Restricted.verify (state : Restricted) (raw : RawCommand) (statement : Formula)
    (proof : Level3.Proof) : Except String Admission.State :=
  let ctx := state.history.context
  if !raw.exactConclusion then .error "VERIFY raw conclusion differs from the statement"
  else if !statement.wellFormed (Admission.arity ctx) then
    .error "VERIFY statement has invalid syntax or arity"
  else if !wrapperGate ctx then .error "Level 5 wrapper hypotheses differ"
  else if Level5.check ctx proof ≠ some [statement] then .error "VERIFY has no checked Level 1 witness"
  else
    let theorems := Admission.insertFormula statement ctx.theorems
    .ok { state.history with context := { ctx with theorems } }

/-- Check the ordered termination roots using the temporary arity extension. -/
@[expose] def Restricted.define (state : Restricted) (definition : Admission.DefineEvent)
    (proof : Level3.Proof) : Except String Restricted := do
  let some claims := proof.dag.claims | throw "invalid termination proof graph root"
  let history ← definition.admitWith state.history claims fun ctx =>
    wrapperGate ctx && Level5.check ctx proof == some claims
  return ⟨history⟩

def level6Fidelity : Formula := Staged.fidelity "LEVEL6.PROOFP"
def level6FidelityPath : String := "Proofs/level6/thm-install-new-proofp-level6.proofp.proof"
def level6FidelityHeader : Object :=
  .application "VERIFY" [.symbol "INSTALL-NEW-PROOFP-LEVEL6.PROOFP", level6Fidelity.toObject]

@[expose] def Restricted.verifyLevel6Fidelity (state : Restricted) (raw : RawCommand)
    (proof : Level3.Proof) : Except String Admission.State :=
  if raw.header = level6FidelityHeader ∧ raw.path = some level6FidelityPath then
    state.verify raw level6Fidelity proof
  else .error "expected the exact Level 6 fidelity VERIFY"

end Silmaril.Milawa.FourthSwitch

module

public import Silmaril.Logic.Milawa.ThirdSwitch.Source.Defs
public import Silmaril.Logic.Milawa.SecondSwitch.Defs

public section

namespace Silmaril.Milawa.ThirdSwitch

open FirstSwitch (RawCommand)

def fidelityPath : String := "Proofs/level4/thm-install-new-proofp-level4.proofp.proof"

def fidelityHeader : Object :=
  .application "VERIFY" [.symbol "INSTALL-NEW-PROOFP-LEVEL4.PROOFP", (Staged.fidelity candidate).toObject]

def switchCommand : RawCommand := ⟨.application "SWITCH" [.symbol candidate], none, none⟩

@[expose] def exactFidelity (raw : RawCommand) : Prop :=
  raw.header = fidelityHeader ∧ raw.path = some fidelityPath

instance (raw : RawCommand) : Decidable (exactFidelity raw) :=
  by unfold exactFidelity; infer_instance

/-- Checked admission by the active Level 3 proof graph. -/
structure Fidelity (state : SecondSwitch.Restricted) : Type where
  checked : ∃ before : SecondSwitch.Restricted, ∃ raw proof,
    exactFidelity raw ∧ before.verify raw (Staged.fidelity candidate) proof = .ok state.history

structure Predecessor where
  state : SecondSwitch.Restricted
  fidelity : Option (Fidelity state) := none

@[expose] def verifyFidelity (prior : SecondSwitch.Restricted) (raw : RawCommand) (proof : Level3.Proof) :
    Except String Predecessor :=
  if exact : exactFidelity raw then
    match checked : prior.verify raw (Staged.fidelity candidate) proof with
    | .ok after => .ok ⟨⟨after⟩, some ⟨⟨prior, raw, proof, exact, checked⟩⟩⟩
    | .error reason => .error reason
  else .error "expected the exact Level 4 fidelity record"

/-- This native successor recognizes the supported Level 4 branches and the Level 3 fallback. -/
structure Restricted where
  history : Admission.State

@[expose] def Predecessor.install (prior : Predecessor) (raw : RawCommand)
    (expected : List (String × Admission.DefinitionKey)) : Except String Restricted :=
  if raw != switchCommand then .error "expected the exact Level 4 SWITCH record"
  else if !hasPinnedBodies expected prior.state.history then .error "Level 4 checker definitions differ"
  else if !(prior.fidelity.isSome &&
      decide (Staged.fidelity candidate ∈ prior.state.history.context.theorems)) then
    .error "the exact Level 4 fidelity formula has not been verified by Level 3"
  else if !Level4.wrapperGate prior.state.history.context then .error "Level 4 wrapper hypotheses differ"
  else .ok ⟨prior.state.history⟩

@[expose] def Restricted.verify (state : Restricted) (raw : RawCommand) (statement : Formula)
    (proof : Level3.Proof) : Except String Admission.State :=
  let ctx := state.history.context
  if !raw.exactConclusion then .error "VERIFY raw conclusion differs from the statement"
  else if !statement.wellFormed (Admission.arity ctx) then
    .error "VERIFY statement has invalid syntax or arity"
  else if !Level4.wrapperGate ctx then .error "Level 4 wrapper hypotheses differ"
  else if Level4.check ctx proof ≠ some [statement] then .error "VERIFY has no checked Level 1 witness"
  else
    let theorems := Admission.insertFormula statement ctx.theorems
    .ok { state.history with context := { ctx with theorems } }


/-- Check the exact ordered termination roots under the temporarily extended
arity table, using the active Level 4 graph. -/
@[expose] def Restricted.define (state : Restricted) (definition : Admission.DefineEvent)
    (proof : Level3.Proof) : Except String Restricted := do
  let some claims := proof.dag.claims | throw "invalid termination proof graph root"
  let history ← definition.admitWith state.history claims fun ctx =>
    Level4.wrapperGate ctx && Level4.check ctx proof == some claims
  return ⟨history⟩

def level5Fidelity : Formula := Staged.fidelity "LEVEL5.PROOFP"
def level5FidelityPath : String := "Proofs/level5/thm-install-new-proofp-level5.proofp.proof"
def level5FidelityHeader : Object :=
  .application "VERIFY" [.symbol "INSTALL-NEW-PROOFP-LEVEL5.PROOFP", level5Fidelity.toObject]

@[expose] def Restricted.verifyLevel5Fidelity (state : Restricted) (raw : RawCommand)
    (proof : Level3.Proof) : Except String Admission.State :=
  if raw.header = level5FidelityHeader ∧ raw.path = some level5FidelityPath then
    state.verify raw level5Fidelity proof
  else .error "expected the exact Level 5 fidelity VERIFY"

end Silmaril.Milawa.ThirdSwitch

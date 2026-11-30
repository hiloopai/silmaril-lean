module

public import Silmaril.Logic.Milawa.SecondSwitch.Source.Defs

public section

namespace Silmaril.Milawa.SecondSwitch

open FirstSwitch (RawCommand)

def fidelityPath : String := "Proofs/level3/thm-install-new-proofp-level3.proofp.proof"

def fidelityHeader : Object :=
  .application "VERIFY" [.symbol "INSTALL-NEW-PROOFP-LEVEL3.PROOFP",
    (Staged.fidelity candidate).toObject]

def switchCommand : RawCommand := ⟨.application "SWITCH" [.symbol candidate], none, none⟩

@[expose] def exactFidelity (raw : RawCommand) : Prop :=
  raw.header = fidelityHeader ∧ raw.path = some fidelityPath

instance (raw : RawCommand) : Decidable (exactFidelity raw) :=
  by unfold exactFidelity; infer_instance

/-- A successful Level 2 admission of the exact source fidelity record into this state. -/
structure Fidelity (state : FirstSwitch.State) : Type where
  checked : ∃ before : FirstSwitch.State, ∃ raw dag,
    exactFidelity raw ∧ before.active = .level2 ∧
      before.admitDagVerify raw (Staged.fidelity candidate) dag = .ok state

structure Predecessor where
  state : FirstSwitch.State
  fidelity : Option (Fidelity state) := none

@[expose] def verifyFidelity (prior : FirstSwitch.State) (raw : RawCommand) (dag : Level2.Dag) :
    Except String Predecessor :=
  if exact : exactFidelity raw then
    if active : prior.active = .level2 then
      match checked : prior.admitDagVerify raw (Staged.fidelity candidate) dag with
      | .ok after => .ok ⟨after, some ⟨⟨prior, raw, dag, exact, active, checked⟩⟩⟩
      | .error reason => .error reason
    else .error "Level 3 fidelity requires the active Level 2 checker"
  else .error "expected the exact Level 3 fidelity record"

/-- The installed native checker uses the pinned Level 3 rules and the Level 2 fallback. -/
structure Restricted where
  history : Admission.State

@[expose] def Predecessor.install (prior : Predecessor) (raw : RawCommand) : Except String Restricted :=
  if raw != switchCommand then .error "expected the exact Level 3 SWITCH record"
  else if prior.state.active ≠ .level2 then .error "Level 3 SWITCH requires the active Level 2 checker"
  else if !hasPinnedBodies prior.state.history then .error "Level 3 checker definitions differ"
  else if !(prior.fidelity.isSome &&
      decide (Staged.fidelity candidate ∈ prior.state.history.context.theorems)) then
    .error "the exact Level 3 fidelity formula has not been verified by Level 2"
  else if !wrapperGate prior.state.history.context then .error "Level 3 wrapper hypotheses differ"
  else .ok ⟨prior.state.history⟩

@[expose] def Restricted.verify (state : Restricted) (raw : RawCommand) (statement : Formula)
    (dag : Level3.Proof) : Except String Admission.State :=
  let ctx := state.history.context
  if !raw.exactConclusion then .error "VERIFY raw conclusion differs from the statement"
  else if !statement.wellFormed (Admission.arity ctx) then
    .error "VERIFY statement has invalid syntax or arity"
  else if !wrapperGate ctx then .error "Level 3 wrapper hypotheses differ"
  else if Level3.check ctx dag ≠ some [statement] then .error "VERIFY has no checked Level 1 witness"
  else
    let theorems := Admission.insertFormula statement ctx.theorems
    .ok { state.history with context := { ctx with theorems } }

@[expose] def Restricted.define (state : Restricted) (definition : Admission.DefineEvent)
    (proof : Level3.Proof) : Except String Restricted := do
  let some claims := proof.dag.claims | throw "invalid termination proof graph root"
  let history ← definition.admitWith state.history claims fun ctx =>
    wrapperGate ctx && Level3.check ctx proof == some claims
  return ⟨history⟩

end Silmaril.Milawa.SecondSwitch

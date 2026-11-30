module

public import Silmaril.Logic.Milawa.FifthSwitch.Source.Defs
public import Silmaril.Logic.Milawa.FourthSwitch.Defs

public section

namespace Silmaril.Milawa.FifthSwitch

open FirstSwitch (RawCommand)

def switchCommand : RawCommand := ⟨.application "SWITCH" [.symbol candidate], none, none⟩

/-- The exact fidelity VERIFY was checked by the active Level 5 verifier in
the state immediately preceding installation. -/
structure Fidelity (state : FourthSwitch.Restricted) : Type where
  checked : ∃ before : FourthSwitch.Restricted, ∃ raw proof,
    before.verifyLevel6Fidelity raw proof = .ok state.history

structure Predecessor where
  state : FourthSwitch.Restricted
  fidelity : Option (Fidelity state) := none

def verifyFidelity (prior : FourthSwitch.Restricted) (raw : RawCommand) (proof : Level3.Proof) :
    Except String Predecessor :=
  match checked : prior.verifyLevel6Fidelity raw proof with
  | .ok after => .ok ⟨⟨after⟩, some ⟨⟨prior, raw, proof, checked⟩⟩⟩
  | .error reason => .error reason

/-- The selected Level 6 profile, using checked recipes and the Level 5 fallback. -/
structure Restricted where
  history : Admission.State

@[expose] def Predecessor.install (prior : Predecessor) (raw : RawCommand)
    (expected : List (String × Admission.DefinitionKey)) : Except String Restricted :=
  if raw != switchCommand then .error "expected the exact Level 6 SWITCH record"
  else if !hasPinnedBodies expected prior.state.history then .error "Level 6 checker definitions differ"
  else if !(prior.fidelity.isSome &&
      decide (FourthSwitch.level6Fidelity ∈ prior.state.history.context.theorems)) then
    .error "the exact Level 6 fidelity formula has not been verified by Level 5"
  else if !wrapperGate prior.state.history.context then .error "Level 6 wrapper hypotheses differ"
  else .ok ⟨prior.state.history⟩

@[expose] def Restricted.verify (state : Restricted) (raw : RawCommand) (statement : Formula)
    (proof : Level6.Proof) : Except String Admission.State :=
  let ctx := state.history.context
  if !raw.exactConclusion then .error "VERIFY raw conclusion differs from the statement"
  else if !statement.wellFormed (Admission.arity ctx) then
    .error "VERIFY statement has invalid syntax or arity"
  else if !wrapperGate ctx then .error "Level 6 wrapper hypotheses differ"
  else if Level6.check ctx proof ≠ some [statement] then .error "VERIFY has no checked Level 1 witness"
  else
    let theorems := Admission.insertFormula statement ctx.theorems
    .ok { state.history with context := { ctx with theorems } }

/-- Check the ordered termination roots under the temporary arity extension. -/
@[expose] def Restricted.define (state : Restricted) (definition : Admission.DefineEvent)
    (proof : Level6.Proof) : Except String Restricted := do
  let some claims := proof.dag.claims | throw "invalid termination proof graph root"
  let history ← definition.admitWith state.history claims fun ctx =>
    wrapperGate ctx && Level6.check ctx proof == some claims
  return ⟨history⟩

end Silmaril.Milawa.FifthSwitch

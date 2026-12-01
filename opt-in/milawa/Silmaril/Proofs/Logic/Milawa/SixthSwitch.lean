module

public import Silmaril.Logic.Milawa.SixthSwitch.Defs
import Silmaril.Logic.Milawa.FifthSwitch.Thms
import Silmaril.Logic.Milawa.Admission.Thms
import Silmaril.Logic.Milawa.Level7.Blocks.Thms

public section

namespace Silmaril.Milawa.SixthSwitch.Proofs

theorem graph_derivable {ctx : Context} {proof : Level7.Proof} {formulas : List Formula}
    (accepted : Level7.check ctx proof = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f := by
  simp only [Level7.check, bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, checked, accepted⟩ := accepted
  split at accepted
  · cases accepted
    exact FifthSwitch.graph_derivable checked
  · contradiction

theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand}
    {expected : List (String × Admission.DefinitionKey)} {next : Restricted}
    (accepted : prior.install raw expected = .ok next) :
    raw = switchCommand ∧ hasPinnedBodies expected prior.state.history = true ∧
      wrapperGate prior.state.history.context = true ∧
      fidelityFormula ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history := by
  by_cases record : raw = switchCommand
  · by_cases pins : hasPinnedBodies expected prior.state.history = true
    · by_cases verified : (prior.fidelity.isSome &&
        decide (fidelityFormula ∈ prior.state.history.context.theorems)) = true
      · by_cases gate : wrapperGate prior.state.history.context = true
        · have parts := verified
          simp only [Bool.and_eq_true, decide_eq_true_eq] at parts
          have same : ({ history := prior.state.history } : Restricted) = next := by
            simpa [Predecessor.install, record, pins, verified, gate] using accepted
          cases receiptEq : prior.fidelity with
          | none => simp [receiptEq] at verified
          | some receipt =>
            exact ⟨record, pins, gate, parts.2, ⟨receipt, rfl⟩, congrArg Restricted.history same.symm⟩
        · simp [Predecessor.install, record, pins, verified, gate] at accepted
      · simp [Predecessor.install, record, pins, verified] at accepted
    · simp [Predecessor.install, record, pins] at accepted
  · simp [Predecessor.install, record] at accepted

theorem checked_fidelity_derivable {before : FifthSwitch.Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level6.Proof} {after : Admission.State} (accepted : checkFidelity before raw proof = .ok after) :
    raw.header = fidelityHeader ∧ raw.path = some fidelityPath ∧
      BaselineDerivable before.history.context fidelityFormula := by
  by_cases exact : raw.header = fidelityHeader ∧ raw.path = some fidelityPath
  · exact ⟨exact.1, exact.2, FifthSwitch.restricted_verify_derivable
      (by simpa [checkFidelity, exact] using accepted)⟩
  · simp [checkFidelity, exact] at accepted

theorem fidelity_derivable {after : FifthSwitch.Restricted} (receipt : Fidelity after) :
    ∃ before : FifthSwitch.Restricted, BaselineDerivable before.history.context fidelityFormula := by
  obtain ⟨before, _, _, checked⟩ := receipt.checked
  exact ⟨before, (checked_fidelity_derivable checked).2.2⟩

private theorem checkGraph_derivable {ctx : Context} {proof : Level7.Proof}
    {recipes : Option Level7.Blocks.Recipes} {formulas : List Formula}
    (accepted : checkGraph ctx proof recipes = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f := by
  cases recipes with
  | none => exact graph_derivable accepted
  | some source => exact (Level7.Blocks.checked (source := source) accepted).2

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level7.Proof} {next : Admission.State}
    {recipes : Option Level7.Blocks.Recipes} (accepted : state.verify raw statement proof recipes = .ok next) :
    BaselineDerivable state.history.context statement := by
  by_cases exact : raw.exactConclusion = true
  · by_cases wellFormed : statement.wellFormed (Admission.arity state.history.context) = true
    · by_cases gate : wrapperGate state.history.context = true
      · by_cases checked : checkGraph state.history.context proof recipes = some [statement]
        · exact checkGraph_derivable checked statement (by simp)
        · simp [Restricted.verify, exact, wellFormed, gate, checked] at accepted
      · simp [Restricted.verify, exact, wellFormed, gate] at accepted
    · simp [Restricted.verify, exact, wellFormed] at accepted
  · simp [Restricted.verify, exact] at accepted

theorem restricted_define_derivable {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level7.Proof} {recipes : Option Level7.Blocks.Recipes}
    (accepted : state.define event proof recipes = .ok next) :
    ∃ ready, state.history.prepare event.name event.formals (.function event.formals event.rawBody) = .ok ready ∧
      ∀ f ∈ event.obligations, BaselineDerivable ready.context f := by
  cases claimsEq : proof.inherited.dag.claims with
  | none => simp [Restricted.define, claimsEq] at accepted
  | some claims =>
    let checked := fun ctx => wrapperGate ctx && checkGraph ctx proof recipes == some claims
    cases admitted : event.admitWith state.history claims checked with
    | error reason =>
      have failed : event.admitWith state.history claims (fun ctx =>
          wrapperGate ctx && checkGraph ctx proof recipes == some claims) = .error reason := admitted
      simp [Restricted.define, claimsEq, failed] at accepted
    | ok history =>
      obtain ⟨ready, prepared, ordered, guards⟩ := Admission.DefineEvent.admitWith_obligations admitted
      change (wrapperGate ready.context && checkGraph ready.context proof recipes == some claims) = true at guards
      simp only [Bool.and_eq_true, beq_iff_eq] at guards
      have result := guards.2
      rw [ordered] at result
      exact ⟨ready, prepared, checkGraph_derivable result⟩

end Silmaril.Milawa.SixthSwitch.Proofs

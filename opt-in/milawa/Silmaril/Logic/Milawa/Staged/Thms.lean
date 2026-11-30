module

public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Proofs.Logic.Milawa.Staged

public section

namespace Silmaril.Milawa.Staged

/-- Derivability in the fixed baseline gives the existing Level 1 semantic validity. -/
theorem baseline_valid {ctx : Context} {formula : Formula} {interpret : Interpretation}
    (theoryValid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
    (ordinal : ctx.induction = true → interpret.OrdinalCompatible)
    (derived : BaselineDerivable ctx formula) : formula.Valid interpret :=
  Proofs.baseline_valid theoryValid compatible ordinal derived

theorem appeal_reflection (profile : Profile) (raw : Object) :
    profile.interpret "LOGIC.APPEALP" [raw] ≠ .nil ↔ (profile.codec.appeal raw).isSome = true :=
  Proofs.appeal_reflection profile raw

theorem conclusion_reflection (profile : Profile) {raw : Object} {appeal : Appeal}
    (decoded : profile.codec.appeal raw = some appeal) :
    profile.codec.formula (profile.interpret "LOGIC.CONCLUSION" [raw]) = some appeal.conclusion :=
  Proofs.conclusion_reflection profile decoded

theorem checker_reflection (profile : Profile) {name : String} (nameOk : name ≠ "LOGIC.PROVABLEP")
    {raw axioms thms atbl : Object} {ctx : Context} {appeal : Appeal}
    (context : profile.decodeContext axioms thms atbl = some ctx)
    (decoded : profile.codec.appeal raw = some appeal) :
    profile.interpret name [raw, axioms, thms, atbl] ≠ .nil ↔
      profile.checker name ctx appeal = true :=
  Proofs.checker_reflection profile nameOk context decoded

theorem provable_reflection (profile : Profile) {raw axioms thms atbl : Object}
    {ctx : Context} {formula : Formula}
    (context : profile.decodeContext axioms thms atbl = some ctx)
    (decoded : profile.codec.formula raw = some formula) :
    profile.interpret "LOGIC.PROVABLEP" [raw, axioms, thms, atbl] ≠ .nil ↔
      BaselineDerivable ctx formula :=
  Proofs.provable_reflection profile context decoded

theorem fidelity_sound (profile : Profile) {name : String} (nameOk : name ≠ "LOGIC.PROVABLEP")
    (valid : (fidelity name).Valid profile.interpret) : profile.CheckerSound name :=
  Proofs.fidelity_sound profile nameOk valid

theorem initial_invariant (profile : Profile) : State.initial.Invariant profile :=
  Proofs.initial_invariant profile

/-- An accepted switch uses the exact recorded claim and changes only the active name. -/
theorem switch_authorized {profile : Profile} {state next : State} {name : String}
    (accepted : state.step profile (.switch name) = some next) :
    profile.eligible name = true ∧
      profile.codec.formula (fidelity name).toObject = some (fidelity name) ∧
      (fidelity name).toObject ∈ state.theorems ∧
      next.active = name ∧ next.theorems = state.theorems :=
  Proofs.switch_authorized accepted

theorem step_invariant {profile : Profile} {state next : State} {event : Event}
    (axioms : profile.ValidObjects profile.axioms) (inv : state.Invariant profile)
    (accepted : state.step profile event = some next) : next.Invariant profile :=
  Proofs.step_invariant axioms inv accepted

theorem run_invariant {profile : Profile} {state next : State} {events : List Event}
    (axioms : profile.ValidObjects profile.axioms) (inv : state.Invariant profile)
    (accepted : state.run profile events = some next) : next.Invariant profile :=
  Proofs.run_invariant axioms inv accepted

theorem commuteOrChecker_derivable {ctx : Context} {appeal : Appeal}
    (accepted : commuteOrChecker ctx appeal = true) : BaselineDerivable ctx appeal.conclusion :=
  Proofs.commuteOrChecker_derivable accepted

end Silmaril.Milawa.Staged

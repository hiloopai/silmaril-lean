module

public import Silmaril.Logic.Milawa.Staged.Defs
public import Silmaril.Logic.Milawa.Thms

public section

namespace Silmaril.Milawa.Staged.Proofs

theorem baseline_valid {ctx : Context} {formula : Formula} {interpret : Interpretation}
    (theoryValid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
    (ordinal : ctx.induction = true → interpret.OrdinalCompatible)
    (derived : BaselineDerivable ctx formula) : formula.Valid interpret := by
  obtain ⟨witness, accepted, rfl⟩ := derived
  exact Appeal.check_sound theoryValid compatible ordinal accepted

private theorem properList_list (objects : List Object) :
    (Object.list objects).properList = some objects := by
  induction objects with
  | nil => rfl
  | cons _ _ ih => simp [Object.list, Object.properList, ih]

private theorem ofBool_ne_nil {b : Bool} : Object.ofBool b ≠ .nil ↔ b = true := by
  cases b <;> decide

private theorem fourArgsFallback (fallback : Interpretation) (name : String)
    (a b c d : Object) :
    baseInterpretation fallback name [a, b, c, d] = fallback name [a, b, c, d] := by
  unfold baseInterpretation
  cases baseFunctions.lookup name with
  | none => rfl
  | some primitive => cases primitive <;> rfl

theorem appeal_reflection (profile : Profile) (raw : Object) :
    profile.interpret "LOGIC.APPEALP" [raw] ≠ .nil ↔ (profile.codec.appeal raw).isSome = true := by
  change Object.ofBool (profile.codec.appeal raw).isSome ≠ .nil ↔ _
  exact ofBool_ne_nil

theorem conclusion_reflection (profile : Profile) {raw : Object} {appeal : Appeal}
    (decoded : profile.codec.appeal raw = some appeal) :
    profile.codec.formula (profile.interpret "LOGIC.CONCLUSION" [raw]) =
      some appeal.conclusion :=
  profile.codec.conclusion decoded

theorem checker_reflection (profile : Profile) {name : String} (nameOk : name ≠ "LOGIC.PROVABLEP")
    {raw axioms thms atbl : Object} {ctx : Context} {appeal : Appeal}
    (context : profile.decodeContext axioms thms atbl = some ctx)
    (decoded : profile.codec.appeal raw = some appeal) :
    profile.interpret name [raw, axioms, thms, atbl] ≠ .nil ↔
      profile.checker name ctx appeal = true := by
  unfold Profile.interpret
  rw [fourArgsFallback]
  simp [nameOk, Profile.checkObject, context, decoded, ofBool_ne_nil]

theorem provable_reflection (profile : Profile) {raw axioms thms atbl : Object}
    {ctx : Context} {formula : Formula}
    (context : profile.decodeContext axioms thms atbl = some ctx)
    (decoded : profile.codec.formula raw = some formula) :
    profile.interpret "LOGIC.PROVABLEP" [raw, axioms, thms, atbl] ≠ .nil ↔
      BaselineDerivable ctx formula := by
  classical
  unfold Profile.interpret
  rw [fourArgsFallback]
  simp [context, decoded, ofBool_ne_nil]

theorem fidelity_sound (profile : Profile) {name : String} (nameOk : name ≠ "LOGIC.PROVABLEP")
    (valid : (fidelity name).Valid profile.interpret) : profile.CheckerSound name := by
  intro raw axioms thms atbl ctx appeal context decoded checked
  let env := bindValues ["X", "AXIOMS", "THMS", "ATBL"] [raw, axioms, thms, atbl]
  have holds := valid env
  change (profile.interpret "LOGIC.APPEALP" [raw] = .nil ∨
    (profile.interpret name [raw, axioms, thms, atbl] = .nil ∨
      profile.interpret "LOGIC.PROVABLEP"
        [profile.interpret "LOGIC.CONCLUSION" [raw], axioms, thms, atbl] ≠ .nil)) at holds
  have isAppeal := (appeal_reflection profile raw).2 (by simp [decoded])
  have proofExists := (holds.resolve_left isAppeal).resolve_left
    ((checker_reflection profile nameOk context decoded).2 checked)
  exact (provable_reflection profile context (conclusion_reflection profile decoded)).1 proofExists

private theorem decodedFormulas_valid {profile : Profile} {objects : List Object}
    {formulas : List Formula} (valid : profile.ValidObjects objects)
    (decoded : profile.codec.formulas objects = some formulas) :
    ∀ formula ∈ formulas, formula.Valid profile.interpret := by
  induction objects generalizing formulas with
  | nil =>
    cases decoded
    simp
  | cons raw rest ih =>
    have ⟨formula, hdecode, hvalid⟩ := valid raw List.mem_cons_self
    simp only [Syntax.formulas, hdecode] at decoded
    cases tail : profile.codec.formulas rest with
    | none => simp [tail] at decoded
    | some fs =>
      simp [tail] at decoded
      subst formulas
      intro f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact hvalid
      · exact ih (fun obj ho => valid obj (List.mem_cons_of_mem _ ho)) tail f mem

private theorem decodedContext_valid {profile : Profile} {state : State} {ctx : Context}
    (axioms : profile.ValidObjects profile.axioms)
    (theorems : profile.ValidObjects state.theorems)
    (decoded : profile.decodeContext (.list profile.axioms) (.list state.theorems)
      profile.arities = some ctx) : ctx.Valid profile.interpret ∧ ctx.induction = false := by
  simp only [Profile.decodeContext, properList_list] at decoded
  cases ha : profile.codec.arities profile.arities <;> simp [ha] at decoded
  case some atbl =>
    cases hx : profile.codec.formulas profile.axioms <;> simp [hx] at decoded
    case some ax =>
      cases ht : profile.codec.formulas state.theorems <;> simp [ht] at decoded
      case some th =>
        subst ctx
        exact ⟨⟨decodedFormulas_valid axioms hx, decodedFormulas_valid theorems ht⟩, rfl⟩

theorem initial_invariant (profile : Profile) : State.initial.Invariant profile := by
  constructor
  · intro raw axioms thms atbl ctx appeal _ _ accepted
    exact ⟨appeal, by simpa [State.initial, Profile.checker] using accepted, rfl⟩
  · simp [Profile.ValidObjects, State.initial]

theorem switch_authorized {profile : Profile} {state next : State} {name : String}
    (accepted : state.step profile (.switch name) = some next) :
    profile.eligible name = true ∧
      profile.codec.formula (fidelity name).toObject = some (fidelity name) ∧
      (fidelity name).toObject ∈ state.theorems ∧
      next.active = name ∧ next.theorems = state.theorems := by
  simp only [State.step] at accepted
  split at accepted
  next guard =>
    cases accepted
    exact ⟨guard.1, guard.2.1, guard.2.2, rfl, rfl⟩
  next => contradiction

theorem step_invariant {profile : Profile} {state next : State} {event : Event}
    (axioms : profile.ValidObjects profile.axioms) (inv : state.Invariant profile)
    (accepted : state.step profile event = some next) : next.Invariant profile := by
  cases event with
  | verify label statement raw =>
    simp only [State.step] at accepted
    cases f : profile.codec.formula statement <;> simp [f] at accepted
    case some formula =>
      cases a : profile.codec.appeal raw <;> simp [a] at accepted
      case some appeal =>
        cases c : profile.decodeContext (.list profile.axioms) (.list state.theorems)
            profile.arities <;> simp [c] at accepted
        case some ctx =>
          by_cases mem : statement ∈ state.theorems
          · simp [mem] at accepted
            obtain ⟨_, rfl⟩ := accepted
            exact ⟨inv.activeSound, inv.theoremsValid⟩
          · simp [mem] at accepted
            obtain ⟨guard, rfl⟩ := accepted
            refine ⟨inv.activeSound, ?_⟩
            have derived := inv.activeSound c a guard.2.2
            have conclusion := profile.codec.conclusion a
            rw [← guard.1, f] at conclusion
            cases conclusion
            obtain ⟨validCtx, disabled⟩ := decodedContext_valid axioms inv.theoremsValid c
            have valid := baseline_valid validCtx (fun _ => baseInterpretation_compatible _)
              (fun enabled => by rw [disabled] at enabled; contradiction) derived
            intro object recorded
            rcases List.mem_cons.mp recorded with rfl | recorded
            · exact ⟨_, f, valid⟩
            · exact inv.theoremsValid _ recorded
  | switch name =>
    obtain ⟨eligible, codec, member, active, theorems⟩ := switch_authorized accepted
    have ⟨formula, decoded, valid⟩ := inv.theoremsValid _ member
    rw [codec] at decoded
    cases decoded
    rw [← active] at valid eligible
    refine ⟨fidelity_sound profile ?_ valid, theorems ▸ inv.theoremsValid⟩
    intro equal
    simp [equal, Profile.eligible] at eligible

theorem run_invariant {profile : Profile} {state next : State} {events : List Event}
    (axioms : profile.ValidObjects profile.axioms) (inv : state.Invariant profile)
    (accepted : state.run profile events = some next) : next.Invariant profile := by
  induction events generalizing state with
  | nil =>
    cases accepted
    exact inv
  | cons event rest ih =>
    cases h : state.step profile event with
    | none => simp [State.run, h] at accepted
    | some middle =>
      exact ih (step_invariant axioms inv h) (by simpa [State.run, h] using accepted)

private theorem expandStep_conclusion {method : Method} {formula : Formula}
    {subproofs : List Appeal} {extras : Option Substitution} {proof : Appeal}
    (expanded : expandStep method formula subproofs extras = some proof) :
    proof.conclusion = formula := by
  cases method <;> try (cases expanded; rfl)
  simp only [expandStep] at expanded
  split at expanded
  next premise =>
    split at expanded
    next =>
      split at expanded
      · cases expanded
        rfl
      · contradiction
    next => contradiction
  next => contradiction

theorem commuteOrChecker_derivable {ctx : Context} {appeal : Appeal}
    (accepted : commuteOrChecker ctx appeal = true) : BaselineDerivable ctx appeal.conclusion := by
  cases h : expandCommuteOr appeal with
  | none => simp [commuteOrChecker, h] at accepted
  | some proof =>
    refine ⟨proof, by simpa [commuteOrChecker, h] using accepted, ?_⟩
    cases appeal with
    | node method formula subproofs extras =>
      cases hs : expandPremises subproofs with
      | none => simp [expandCommuteOr, hs] at h
      | some expanded =>
        change proof.conclusion = formula
        exact expandStep_conclusion (by simpa [expandCommuteOr, hs] using h)

end Silmaril.Milawa.Staged.Proofs

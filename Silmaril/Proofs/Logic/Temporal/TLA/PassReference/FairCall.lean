module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms
import Silmaril.Logic.Temporal.TLA.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairCall

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

theorem sameFairness_eq {a b : Surface.Fairness} (h : sameFairness a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-! ## The call -/

/-- A lowered call evaluates to the reference meaning of the call: the actual's
term evaluates to its meaning, so the one-entry binder environments agree, and
`Input.lower_denote` applies to the callee's body. -/
theorem lowerCall_denote {input : FairCallsInput} {callee : BindingId} {argument : Site} {actual : Shape}
    {term : Term signature} (h : input.lowerCall callee argument actual = some term) :
    ∃ meaning, input.denoteCall I.data I.booleans rigid callee argument actual = some meaning ∧
      Evaluates I.data I.booleans I.external rigid term meaning := by
  unfold FairCallsInput.lowerCall at h
  split at h
  · rename_i hact
    cases hc : input.callee callee with
    | none => simp [hc] at h
    | some body =>
      simp only [hc] at h
      cases ha : input.spec.lower (signature := signature) [] argument actual with
      | none => simp [ha] at h
      | some lowered =>
        cases hs : Shape.ofSurface body.body with
        | none => simp [ha, hs] at h
        | some shape =>
          simp only [ha, hs] at h
          obtain ⟨ma, hda, eva⟩ :=
            Input.lower_denote I.data I.booleans I.external rigid input.spec actual Agrees.nil ha
          obtain ⟨m, hdm, evm⟩ :=
            Input.lower_denote I.data I.booleans I.external rigid body shape (Agrees.cons eva Agrees.nil) h
          refine ⟨m, ?_, evm⟩
          simp [FairCallsInput.denoteCall, hact, hda, FairCallsInput.denoteCallWith, hc, hs, hdm]
  · cases h

/-- A checked action evaluates to the reference meaning of the resolved action. -/
theorem checkAction_denote (input : FairCallsInput) (action : FairAction)
    {p : DataElab.Temporal.Predicate signature} (h : input.checkAction action p = true) :
    ∃ meaning, input.denoteAction I.data I.booleans rigid action = some meaning ∧
      PredicateEvaluates I rigid p meaning := by
  cases action with
  | named id => exact SpecInput.checkDefinition_denote I rigid input.actions _ _ h
  | call callee argument actual =>
    cases p with
    | data e =>
      simp only [FairCallsInput.checkAction] at h
      split at h
      · rename_i lowered hl
        rw [Term.sameCore_eq h] at hl
        obtain ⟨m, hm, ev⟩ := lowerCall_denote I rigid hl
        exact ⟨m, hm, fun current next witnesses => ev current next witnesses⟩
      · cases h
    | _ => simp [FairCallsInput.checkAction] at h

/-- Capture-free instantiation: the call's meaning is the callee's meaning
applied to the actual's meaning, denoted at the call site with no binder. -/
theorem denoteCall_eq_some {ops : DataOperations V} {B : Booleans V} {input : FairCallsInput}
    {callee : BindingId} {argument : Site} {actual : Shape} {meaning : Meaning V} :
    input.denoteCall ops B rigid callee argument actual = some meaning ↔
      actual.isActual = true ∧ ∃ value, input.spec.denote ops B rigid [] argument actual = some value ∧
        input.denoteCallWith ops B rigid callee value = some meaning := by
  unfold FairCallsInput.denoteCall
  split
  · rename_i hact
    simp [hact, Option.bind_eq_some_iff]
  · rename_i hact
    simp [hact]

/-- An admitted actual is a state function: its meaning ignores the next state. -/
theorem denote_actual_state {ops : DataOperations V} {B : Booleans V} {input : Input} {site : Site}
    {actual : Shape} {value : Meaning V} (admitted : actual.isActual = true)
    (h : input.denote ops B rigid [] site actual = some value) :
    ∀ current next next', value current next = value current next' := by
  cases actual with
  | name =>
    simp only [Input.denote] at h
    split at h
    · cases h
    · rename_i id _
      simp only [List.lookup, Option.map_eq_some_iff] at h
      obtain ⟨leaf, _, rfl⟩ := h
      intro current next next'
      cases leaf <;> rfl
  | numeral v =>
    simp only [Input.denote, Option.some.injEq] at h
    subst h
    intro _ _ _
    rfl
  | _ => simp [Shape.isActual] at admitted

/-- With an admitted actual, the call means the callee's body with the
parameter bound to a state function `value`, the actual's meaning. -/
theorem denoteCall_state {ops : DataOperations V} {B : Booleans V} {input : FairCallsInput}
    {callee : BindingId} {argument : Site} {actual : Shape} {meaning : Meaning V}
    (h : input.denoteCall ops B rigid callee argument actual = some meaning) :
    ∃ value : (BindingId → V) → V,
      input.spec.denote ops B rigid [] argument actual = some (fun current _ => value current) ∧
      input.denoteCallWith ops B rigid callee (fun current _ => value current) = some meaning := by
  obtain ⟨admitted, m, hm, hcall⟩ := (denoteCall_eq_some rigid).mp h
  have state := denote_actual_state rigid admitted hm
  have heq : m = fun current _ => m current current := by
    funext current next
    exact state current next current
  exact ⟨fun current => m current current, heq ▸ hm, heq ▸ hcall⟩

/-! ## One clause -/

theorem denoteClauses_append (input : FairCallsInput) (xs ys : List FairActionClause) :
    input.denoteClauses I.data I.booleans rigid (xs ++ ys) =
      (do let a ← input.denoteClauses I.data I.booleans rigid xs
          let b ← input.denoteClauses I.data I.booleans rigid ys
          return a ++ b) := by
  simp only [FairCallsInput.denoteClauses, List.mapM_append]

/-- One certified clause is the Core clause of its reference meanings. -/
theorem certifiesClause_toFormula {input : FairCallsInput} {clause : FairActionClause}
    {kind : Surface.Fairness} {p : DataElab.Temporal.Predicate signature}
    {obs : DataElab.Temporal.Observation signature}
    (certified : input.certifiesClause clause kind p obs = true) :
    ∃ meaning : FairMeaning V,
      input.denoteClauses I.data I.booleans rigid [clause] = some [meaning] ∧
      (DataElab.Temporal.Form.fairness kind p obs).toFormula I rigid = meaning.formula I.booleans := by
  unfold FairCallsInput.certifiesClause at certified
  simp only [Bool.and_eq_true] at certified
  obtain ⟨⟨ck, ca⟩, co⟩ := certified
  obtain ⟨action, ha, eva⟩ := checkAction_denote I rigid input clause.action ca
  obtain ⟨observation, ho, evo⟩ := Input.checkObservation_denote I rigid input.spec _ co
  refine ⟨⟨clause.kind, action, observation⟩, by
    simp [FairCallsInput.denoteClauses, ha, ho], ?_⟩
  rw [← sameFairness_eq ck]
  have hA : p.actionIn I rigid (fun _ => (Operations.base (fragment := .core) I.data).enum []) id =
      fun s t => I.booleans.holds (action s t) := by
    funext s t; exact congrArg _ (eva s t _)
  have hO : obs.evalIn I rigid (fun _ => (Operations.base (fragment := .core) I.data).enum []) id =
      subscriptValue observation := by
    funext s; exact evo _ s
  cases kind <;>
    simp only [DataElab.Temporal.Form.toFormula, DataElab.Temporal.Form.toFormulaWith,
      DataElab.Temporal.Form.toFormulaIn, FairMeaning.formula, fairClause, hA, hO]

/-! ## The infix chain -/

theorem certifiesRev_cons {input : FairCallsInput} {clause : FairActionClause}
    {rest : List FairActionClause} {form : DataElab.Temporal.Form signature}
    (h : input.certifiesRev (clause :: rest) form = true) :
    ∃ left kind p obs, form = .binary .and left (.fairness kind p obs) ∧
      input.certifiesClause clause kind p obs = true ∧ input.certifiesRev rest left = true := by
  cases form <;> try (simp [FairCallsInput.certifiesRev] at h; done)
  case binary op l r =>
    cases op <;> cases r <;> simp [FairCallsInput.certifiesRev] at h ⊢
    exact ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩

theorem certifiesRev_toFormula (input : FairCallsInput) :
    ∀ (rev : List FairActionClause) (form : DataElab.Temporal.Form signature),
      input.certifiesRev rev form = true →
      ∃ init next observation clauses,
        input.safety.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
        input.denoteClauses I.data I.booleans rigid rev.reverse = some clauses ∧
        form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses
  | [], form, certified => by
    unfold FairCallsInput.certifiesRev at certified
    simp only [Bool.and_eq_true] at certified
    obtain ⟨init, next, observation, hparts, hsafe⟩ := SpecInput.certifies_toFormula I rigid certified.2
    exact ⟨init, next, observation, [], hparts, rfl, hsafe⟩
  | clause :: rest, form, certified => by
    obtain ⟨left, kind, p, obs, rfl, hclause, hrest⟩ := certifiesRev_cons certified
    obtain ⟨meaning, hm, hformula⟩ := certifiesClause_toFormula I rigid hclause
    obtain ⟨init, next, observation, clauses, hparts, hclauses, hleft⟩ :=
      certifiesRev_toFormula input rest left hrest
    refine ⟨init, next, observation, clauses ++ [meaning], hparts, ?_, ?_⟩
    · rw [List.reverse_cons, denoteClauses_append, hclauses, hm]
      rfl
    · show DataElab.Temporal.Form.binaryFormula .and (left.toFormula I rigid)
        ((DataElab.Temporal.Form.fairness kind p obs).toFormula I rigid) = _
      rw [hleft, hformula]
      simp only [fairClausesSpec, fairClausesConj, List.foldl_append]
      rfl

theorem certifies_toFormula {input : FairCallsInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, hclauses, heq⟩ :=
    certifiesRev_toFormula I rigid input _ form certified
  rw [List.reverse_reverse] at hclauses
  exact ⟨init, next, observation, clauses, by simp [FairCallsInput.denoteParts, hparts, hclauses], heq⟩

theorem toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCalls registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairCalls I.data I.booleans rigid registry id =
        some (fairClausesSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, heq⟩ := certifies_toFormula I rigid certified.certified
  refine ⟨init, next, observation, clauses, hparts, ?_, heq⟩
  simp [denoteFairCalls, certified.selected, FairCallsInput.denote, hparts]

theorem sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCalls registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) := by
  obtain ⟨init, next, observation, clauses, parts, _, equal⟩ := toFormula_eq I rigid certified
  exact ⟨init, next, observation, clauses, parts, by rw [equal]; exact fairClausesSpec_sat_iff _ _ _ _ _ σ⟩

/-! ## The bulleted list -/

theorem certifiesItems_toFormula (input : FairCallsInput) :
    ∀ (clauses : List FairActionClause) (items : List (DataElab.Temporal.Form signature)),
      input.certifiesItems clauses items = true →
      ∃ meanings, input.denoteClauses I.data I.booleans rigid clauses = some meanings ∧
        DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid
            (fun _ => (Operations.base (fragment := .core) I.data).enum []) id =
          meanings.foldr (fun clause rest => .conj (clause.formula I.booleans) rest) (.state fun _ => True)
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, certified => by simp [FairCallsInput.certifiesItems] at certified
  | _ :: _, [], certified => by simp [FairCallsInput.certifiesItems] at certified
  | clause :: clauses, item :: items, certified => by
    cases item <;> try (simp [FairCallsInput.certifiesItems] at certified; done)
    case fairness kind p obs =>
      simp only [FairCallsInput.certifiesItems, Bool.and_eq_true] at certified
      obtain ⟨meaning, hm, hformula⟩ := certifiesClause_toFormula I rigid certified.1
      obtain ⟨meanings, hms, hitems⟩ := certifiesItems_toFormula input clauses items certified.2
      refine ⟨meaning :: meanings, ?_, ?_⟩
      · rw [show clause :: clauses = [clause] ++ clauses from rfl, denoteClauses_append, hm, hms]
        rfl
      · show DataElab.Temporal.Form.binaryFormula .and
          ((DataElab.Temporal.Form.fairness kind p obs).toFormula I rigid)
          (DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid
            (fun _ => (Operations.base (fragment := .core) I.data).enum []) id) = _
        rw [hformula, hitems]
        rfl

theorem certifiesBullets_junction {input : FairCallsInput} {form : DataElab.Temporal.Form signature}
    (h : input.certifiesBullets form = true) :
    ∃ safe items, form = .junction .conjunction (safe :: items) ∧
      input.safe = .declared input.safety.spec.home ∧ input.safety.certifies safe = true ∧
      input.certifiesItems input.clauses items = true := by
  cases form <;> try (simp [FairCallsInput.certifiesBullets] at h; done)
  case junction kind items =>
    cases kind <;> cases items <;> simp [FairCallsInput.certifiesBullets] at h ⊢
    exact ⟨_, _, ⟨rfl, rfl⟩, h.1.1, h.1.2, h.2⟩

theorem certifiesBullets_toFormula {input : FairCallsInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifiesBullets form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses := by
  obtain ⟨safe, items, rfl, -, hsafe, hitems⟩ := certifiesBullets_junction certified
  obtain ⟨init, next, observation, hparts, hformula⟩ := SpecInput.certifies_toFormula I rigid hsafe
  obtain ⟨clauses, hclauses, hjunction⟩ := certifiesItems_toFormula I rigid input _ _ hitems
  refine ⟨init, next, observation, clauses, by simp [FairCallsInput.denoteParts, hparts, hclauses], ?_⟩
  show DataElab.Temporal.Form.binaryFormula .and (safe.toFormula I rigid)
    (DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid
      (fun _ => (Operations.base (fragment := .core) I.data).enum []) id) = _
  rw [hformula, hjunction]
  rfl

theorem bullets_toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCallBullets registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairCallBullets I.data I.booleans rigid registry id =
        some (fairBulletsSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, heq⟩ := certifiesBullets_toFormula I rigid certified.certified
  refine ⟨init, next, observation, clauses, hparts, ?_, heq⟩
  simp [denoteFairCallBullets, certified.selected, FairCallsInput.denoteBullets, hparts]

theorem bullets_sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCallBullets registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) := by
  obtain ⟨init, next, observation, clauses, parts, _, equal⟩ := bullets_toFormula_eq I rigid certified
  refine ⟨init, next, observation, clauses, parts, ?_⟩
  rw [equal, fairBulletsSpec_sat_iff_fairClausesSpec]
  exact fairClausesSpec_sat_iff _ _ _ _ _ σ

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairCall

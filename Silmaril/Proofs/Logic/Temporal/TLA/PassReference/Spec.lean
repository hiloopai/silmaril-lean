module

public import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.Thms
import Silmaril.Logic.Temporal.TLA.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference.Spec

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

theorem certifiesAt_denote {input : Input} {site : Site} {shape : Shape} {term : Term signature}
    (certified : input.certifiesAt site shape term = true) :
    ∃ meaning, input.denote I.data I.booleans rigid [] site shape = some meaning ∧
      Evaluates I.data I.booleans I.external rigid term meaning := by
  unfold Input.certifiesAt at certified
  split at certified
  · rename_i lowered h
    rw [← Term.sameCore_eq certified]
    exact Input.lower_denote I.data I.booleans I.external rigid input shape Agrees.nil h
  · cases certified

theorem certifiesData_denote {input : Input} {site : Site} {shape : Shape}
    {p : DataElab.Temporal.Predicate signature} (certified : input.certifiesData site shape p = true) :
    ∃ meaning, input.denote I.data I.booleans rigid [] site shape = some meaning ∧
      PredicateEvaluates I rigid p meaning := by
  cases p with
  | data e =>
    obtain ⟨meaning, h, ev⟩ := certifiesAt_denote I rigid certified
    exact ⟨meaning, h, fun current next witnesses => ev current next witnesses⟩
  | _ => cases certified

theorem denotePredicate_of_denote {ops : DataOperations V} {B : Booleans V} {input : Input}
    {expand : BindingId → Option (Meaning V)} {site : Site} {shape : Shape} {meaning : Meaning V}
    (h : input.denote ops B rigid [] site shape = some meaning) :
    input.denotePredicate ops B rigid expand site shape = some meaning := by
  cases shape <;> simp [Input.denotePredicate, h]

theorem checkPredicate_denote (input : Input)
    {expand : BindingId → DataElab.Temporal.Predicate signature → Bool}
    {meanings : BindingId → Option (Meaning V)}
    (sound : ∀ id p, expand id p = true →
      ∃ meaning, meanings id = some meaning ∧ PredicateEvaluates I rigid p meaning)
    (shape : Shape) :
    ∀ {site : Site} {p : DataElab.Temporal.Predicate signature},
      input.checkPredicate expand site shape p = true →
      ∃ meaning, input.denotePredicate I.data I.booleans rigid meanings site shape = some meaning ∧
        PredicateEvaluates I rigid p meaning := by
  have data : ∀ {site shape} {p : DataElab.Temporal.Predicate signature},
      input.certifiesData site shape p = true →
      ∃ meaning, input.denotePredicate I.data I.booleans rigid meanings site shape = some meaning ∧
        PredicateEvaluates I rigid p meaning := fun h =>
    let ⟨meaning, hd, ev⟩ := certifiesData_denote I rigid h
    ⟨meaning, denotePredicate_of_denote rigid hd, ev⟩
  induction shape with
  | name =>
    intro site p checked
    simp only [Input.checkPredicate, Bool.or_eq_true] at checked
    rcases checked with checked | checked
    · exact data checked
    · cases target : input.target site.path with
      | none => simp [target] at checked
      | some id =>
        simp only [target, Bool.and_eq_true, Option.isNone_iff_eq_none] at checked
        obtain ⟨meaning, hm, ev⟩ := sound id p checked.2
        refine ⟨meaning, ?_, ev⟩
        simp [Input.denotePredicate, Input.denote, target, checked.1, hm, List.lookup]
  | «prefix» operand ih =>
    intro site p checked
    simp only [Input.checkPredicate, Bool.or_eq_true] at checked
    rcases checked with checked | checked
    · exact data checked
    · split at checked
      · rename_i q op
        obtain ⟨inner, hinner, ev⟩ := ih checked
        refine ⟨fun current next => Booleans.negate I.booleans (inner current next), ?_, ?_⟩
        · simp only [Input.denotePredicate, op, hinner, Option.map_some]
          cases hd : input.denote I.data I.booleans rigid [] site (.prefix operand) with
          | none => rfl
          | some whole =>
            simp only [Input.denote, op, Option.map_eq_some_iff] at hd
            obtain ⟨m, hm, rfl⟩ := hd
            rw [denotePredicate_of_denote rigid hm] at hinner
            cases hinner
            rfl
        · intro current next witnesses
          simp only [DataElab.Temporal.Predicate.evalIn, Booleans.negate]
          rw [ev current next witnesses]
      · cases checked
  | «infix» left right ihl ihr =>
    intro site p checked
    simp only [Input.checkPredicate, Bool.or_eq_true] at checked
    rcases checked with checked | checked
    · exact data checked
    · split at checked
      · rename_i op l r op' hop
        simp only [Bool.and_eq_true, beq_iff_eq] at checked
        obtain ⟨⟨rfl, cl⟩, cr⟩ := checked
        obtain ⟨ml, hml, evl⟩ := ihl cl
        obtain ⟨mr, hmr, evr⟩ := ihr cr
        refine ⟨fun current next => op.eval I.booleans (ml current next) (mr current next), ?_, ?_⟩
        · simp only [Input.denotePredicate, hop, hml, hmr, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def]
          cases hd : input.denote I.data I.booleans rigid [] site (.infix left right) with
          | none => rfl
          | some whole =>
            simp only [Input.denote, hop, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
            obtain ⟨a, ha, b, hb, hab⟩ := hd
            rw [denotePredicate_of_denote rigid ha] at hml
            rw [denotePredicate_of_denote rigid hb] at hmr
            cases hml; cases hmr; cases hab
            rfl
        · intro current next witnesses
          simp only [DataElab.Temporal.Predicate.evalIn]
          rw [evl current next witnesses, evr current next witnesses]
      · cases checked
  | numeral value =>
    intro site p checked
    exact data (by simpa [Input.checkPredicate] using checked)
  | «postfix» operand _ =>
    intro site p checked
    exact data (by simpa [Input.checkPredicate] using checked)
  | letIn definition body _ _ =>
    intro site p checked
    exact data (by simpa [Input.checkPredicate] using checked)

theorem checkDefinition_denote (input : SpecInput) :
    ∀ (fuel : Nat) (id : BindingId) (p : DataElab.Temporal.Predicate signature),
      input.checkDefinition fuel id p = true →
      ∃ meaning, input.denoteDefinition I.data I.booleans rigid fuel id = some meaning ∧
        PredicateEvaluates I rigid p meaning
  | 0, _, _, checked => by simp [SpecInput.checkDefinition] at checked
  | fuel + 1, id, p, checked => by
    simp only [SpecInput.checkDefinition] at checked
    split at checked
    · cases checked
    · rename_i body hbody
      split at checked
      · cases checked
      · rename_i shape hshape
        rw [SpecInput.denoteDefinition, hbody]
        simp only [hshape]
        exact checkPredicate_denote I rigid body
          (fun id p h => checkDefinition_denote input fuel id p h) shape checked

theorem checkObservation_denote (input : Input) :
    ∀ (subscript : List (Site × Shape)) (observation : DataElab.Temporal.Observation signature),
      input.checkObservation subscript observation = true →
      ∃ meanings, input.denoteObservation I.data I.booleans rigid subscript = some meanings ∧
        ∀ witnesses s, observation.map (fun e => e.eval I rigid witnesses s s) =
          meanings.map fun meaning => meaning s s
  | [], [], _ => ⟨[], rfl, fun _ _ => rfl⟩
  | (site, shape) :: rest, e :: es, checked => by
    simp only [Input.checkObservation, Bool.and_eq_true] at checked
    obtain ⟨meaning, hm, ev⟩ := certifiesAt_denote I rigid checked.1
    obtain ⟨meanings, hms, evs⟩ := checkObservation_denote input rest es checked.2
    refine ⟨meaning :: meanings, by simp [Input.denoteObservation, hm, hms], fun witnesses s => ?_⟩
    simp only [List.map_cons, evs witnesses s]
    exact congrArg (· :: _) (ev s s witnesses)
  | [], _ :: _, checked | _ :: _, [], checked => absurd checked Bool.false_ne_true

theorem certifies_toFormula {input : SpecInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation, input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      form.toFormula I rigid = safety I.booleans init next observation := by
  unfold SpecInput.certifies at certified
  split at certified
  · rename_i p q obs
    simp only [Bool.and_eq_true] at certified
    obtain ⟨⟨ci, cn⟩, co⟩ := certified
    obtain ⟨init, hi, evi⟩ := checkDefinition_denote I rigid input _ _ _ ci
    obtain ⟨next, hn, evn⟩ := checkDefinition_denote I rigid input _ _ _ cn
    obtain ⟨observation, ho, evo⟩ := checkObservation_denote I rigid input.spec _ _ co
    refine ⟨init, next, observation, by simp [SpecInput.denoteParts, hi, hn, ho], ?_⟩
    simp only [DataElab.Temporal.Form.toFormula, DataElab.Temporal.Form.toFormulaWith,
      DataElab.Temporal.Form.toFormulaIn, DataElab.Temporal.Form.binaryFormula, safety,
      DataElab.Temporal.Predicate.actionIn]
    congr
    · funext s; exact congrArg _ (evi s s _)
    · funext s t; exact congrArg _ (evn s t _)
    · funext s; exact evo _ s
  · cases certified

theorem toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpec registry signature id) :
    ∃ init next observation, certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      denoteSpec I.data I.booleans rigid registry id = some (safety I.booleans init next observation) ∧
      certified.formula.toFormula I rigid = safety I.booleans init next observation := by
  obtain ⟨init, next, observation, hparts, heq⟩ := certifies_toFormula I rigid certified.certified
  refine ⟨init, next, observation, hparts, ?_, heq⟩
  simp [denoteSpec, certified.selected, SpecInput.denote, hparts]

theorem eval_ofProp (B : Booleans V) (op : Logic) (p q : Prop) :
    op.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (op.holds p q) := by
  classical
  have distinct : B.trueValue ≠ B.falseValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  cases op <;> by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.ofProp, Booleans.IsBoolean, hp, hq, B.holds_true,
      B.not_holds_false, distinct, distinct.symm]

theorem safety_sat_iff (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (σ : Behavior (BindingId → V)) :
    (safety B init next observation).Sat σ ↔
      B.holds (init (σ 0) (σ 0)) ∧ ∀ j, B.holds (next (σ j) (σ (j + 1))) ∨
        observation.map (fun meaning => meaning (σ (j + 1)) (σ (j + 1))) =
          observation.map fun meaning => meaning (σ j) (σ j) := by
  simp only [Formula.Sat, safety, Formula.Holds, Action.bracket, Action.unchanged, Action.prime,
    Action.current, Nat.zero_le, true_implies]

theorem safety_sat_iff_spec (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (σ : Behavior (BindingId → V)) :
    (safety B init next observation).Sat σ ↔
      (Formula.spec (fun s => B.holds (init s s)) (fun s t => B.holds (next s t))
        (fun s => observation.map fun meaning => meaning s s) (.state fun _ => True)).Sat σ := by
  simp only [Formula.Sat, safety, Formula.spec, Formula.Holds, and_true]

theorem safety_invariant {B : Booleans V} {init next : Meaning V} {observation : List (Meaning V)}
    {P : (BindingId → V) → Prop} (initial : ∀ s, B.holds (init s s) → P s)
    (preserve : ∀ s t, P s → (Action.bracket (fun s t => B.holds (next s t))
      (fun s => observation.map fun meaning => meaning s s)) s t → P t) :
    (safety B init next observation).Entails (.always (.state P)) := fun σ h =>
  Formula.spec_invariant (.state fun _ => True) initial preserve σ
    ((safety_sat_iff_spec B init next observation σ).mp h)

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference.Spec

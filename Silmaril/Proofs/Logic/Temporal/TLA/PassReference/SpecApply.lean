module

public import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
import Silmaril.Logic.Temporal.TLA.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecApply

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

/-! ## Soundness -/

theorem checkBody_denote (input : SpecApplyInput) (body : Input)
    {expand : BindingId → DataElab.Temporal.Predicate signature → Bool}
    {meanings : BindingId → Option (Meaning V)}
    (sound : ∀ id p, expand id p = true →
      ∃ meaning, meanings id = some meaning ∧ PredicateEvaluates I rigid p meaning) :
    ∀ (shape : CallBody) {site : Site} {p : DataElab.Temporal.Predicate signature},
      input.checkBody body expand site shape p = true →
      ∃ meaning, input.denoteBody I.data I.booleans rigid body meanings site shape = some meaning ∧
        PredicateEvaluates I rigid p meaning
  | .shape shape, site, p, checked => by
    simp only [SpecApplyInput.checkBody] at checked
    exact Input.checkPredicate_denote I rigid body sound shape checked
  | .call callee arguments, site, p, checked => by
    simp only [SpecApplyInput.checkBody] at checked
    exact CallScope.checkCall_denote I rigid _ checked
  | .not operand, site, p, checked => by
    simp only [SpecApplyInput.checkBody] at checked
    split at checked
    · rename_i q op
      obtain ⟨inner, hinner, ev⟩ := checkBody_denote input body sound operand checked
      refine ⟨fun current next => Booleans.negate I.booleans (inner current next), ?_, ?_⟩
      · simp only [SpecApplyInput.denoteBody, op, hinner, Option.map_some]
      · intro current next witnesses
        simp only [DataElab.Temporal.Predicate.evalIn, Booleans.negate]
        rw [ev current next witnesses]
    · cases checked
  | .logic left right, site, p, checked => by
    simp only [SpecApplyInput.checkBody] at checked
    split at checked
    · rename_i op l r op' hop
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨⟨rfl, cl⟩, cr⟩ := checked
      obtain ⟨ml, hml, evl⟩ := checkBody_denote input body sound left cl
      obtain ⟨mr, hmr, evr⟩ := checkBody_denote input body sound right cr
      refine ⟨fun current next => op.eval I.booleans (ml current next) (mr current next), ?_, ?_⟩
      · simp only [SpecApplyInput.denoteBody, hop, hml, hmr, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def]
      · intro current next witnesses
        simp only [DataElab.Temporal.Predicate.evalIn]
        rw [evl current next witnesses, evr current next witnesses]
    · cases checked

theorem checkDefinition_denote (input : SpecApplyInput) :
    ∀ (fuel : Nat) (id : BindingId) (p : DataElab.Temporal.Predicate signature),
      input.checkDefinition fuel id p = true →
      ∃ meaning, input.denoteDefinition I.data I.booleans rigid fuel id = some meaning ∧
        PredicateEvaluates I rigid p meaning
  | 0, _, _, checked => by simp [SpecApplyInput.checkDefinition] at checked
  | fuel + 1, id, p, checked => by
    simp only [SpecApplyInput.checkDefinition] at checked
    split at checked
    · cases checked
    · rename_i body hbody
      split at checked
      · cases checked
      · rename_i shape hshape
        rw [SpecApplyInput.denoteDefinition, hbody]
        simp only [hshape]
        exact checkBody_denote I rigid input body
          (fun id p h => checkDefinition_denote input fuel id p h) shape checked

theorem certifies_toFormula {input : SpecApplyInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation, input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      form.toFormula I rigid = safety I.booleans init next observation := by
  unfold SpecApplyInput.certifies at certified
  split at certified
  · rename_i p q obs
    simp only [Bool.and_eq_true] at certified
    obtain ⟨⟨ci, cn⟩, co⟩ := certified
    obtain ⟨init, hi, evi⟩ := checkDefinition_denote I rigid input _ _ _ ci
    obtain ⟨next, hn, evn⟩ := checkDefinition_denote I rigid input _ _ _ cn
    obtain ⟨observation, ho, evo⟩ := Input.checkObservation_denote I rigid input.safety.spec _ co
    refine ⟨init, next, observation, by simp [SpecApplyInput.denoteParts, hi, hn, ho], ?_⟩
    simp only [DataElab.Temporal.Form.toFormula, DataElab.Temporal.Form.toFormulaWith,
      DataElab.Temporal.Form.toFormulaIn, DataElab.Temporal.Form.binaryFormula, safety,
      DataElab.Temporal.Predicate.actionIn]
    congr
    · funext s; exact congrArg _ (evi s s _)
    · funext s t; exact congrArg _ (evn s t _)
    · funext s; exact evo _ s
  · cases certified

theorem toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecApply registry signature id) :
    ∃ init next observation, certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      denoteSpecApply I.data I.booleans rigid registry id = some (safety I.booleans init next observation) ∧
      certified.formula.toFormula I rigid = safety I.booleans init next observation := by
  obtain ⟨init, next, observation, hparts, heq⟩ := certifies_toFormula I rigid certified.certified
  refine ⟨init, next, observation, hparts, ?_, heq⟩
  simp [denoteSpecApply, certified.selected, SpecApplyInput.denote, hparts]

/-! ## Every `Spec` certificate is a certificate here -/

/-- A fragment subtree is read as one leaf. -/
theorem read_of_shape (input : Input) {site : Site} {expr : Surface.Expr} {shape : Shape}
    (h : Shape.ofSurface expr = some shape) : CallBody.read input site expr = some (.shape shape) := by
  unfold CallBody.read
  split
  · simp [Shape.ofSurface] at h
  · simp only [h]
  · simp only [h]
  · simp [h]

theorem checkPredicate_mono (input : Input)
    {expand expand' : BindingId → DataElab.Temporal.Predicate signature → Bool}
    (mono : ∀ id p, expand id p = true → expand' id p = true) :
    ∀ (shape : Shape) {site : Site} {p : DataElab.Temporal.Predicate signature},
      input.checkPredicate expand site shape p = true → input.checkPredicate expand' site shape p = true
  | .name, site, p, h => by
    simp only [Input.checkPredicate, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl h
    · refine .inr ?_
      split at h
      · rename_i id target
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, mono id p h.2⟩
      · cases h
  | .prefix operand, site, p, h => by
    simp only [Input.checkPredicate, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl h
    · refine .inr ?_
      split at h
      · exact checkPredicate_mono input mono operand h
      · cases h
  | .infix left right, site, p, h => by
    simp only [Input.checkPredicate, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl h
    · refine .inr ?_
      split at h
      · rename_i op l r op' hop
        simp only [Bool.and_eq_true] at h
        simp only [Bool.and_eq_true]
        exact ⟨⟨h.1.1, checkPredicate_mono input mono left h.1.2⟩, checkPredicate_mono input mono right h.2⟩
      · cases h
  | .numeral _, _, _, h => by simpa [Input.checkPredicate] using h
  | .postfix _, _, _, h => by simpa [Input.checkPredicate] using h
  | .letIn _ _, _, _, h => by simpa [Input.checkPredicate] using h

theorem denotePredicate_mono {ops : DataOperations V} {B : Booleans V} (input : Input)
    {expand expand' : BindingId → Option (Meaning V)}
    (mono : ∀ id meaning, expand id = some meaning → expand' id = some meaning) :
    ∀ (shape : Shape) {site : Site} {meaning : Meaning V},
      input.denotePredicate ops B rigid expand site shape = some meaning →
      input.denotePredicate ops B rigid expand' site shape = some meaning
  | .name, site, meaning, h => by
    simp only [Input.denotePredicate, Option.or_eq_some_iff] at h ⊢
    rcases h with h | ⟨h0, h⟩
    · exact .inl h
    · refine .inr ⟨h0, ?_⟩
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨id, hid, h⟩ := h
      exact ⟨id, hid, mono id meaning h⟩
  | .prefix operand, site, meaning, h => by
    simp only [Input.denotePredicate, Option.or_eq_some_iff] at h ⊢
    rcases h with h | ⟨h0, h⟩
    · exact .inl h
    · refine .inr ⟨h0, ?_⟩
      split at h
      · simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨m, hm, rfl⟩ := h
        exact ⟨m, denotePredicate_mono input mono operand hm, rfl⟩
      · cases h
  | .infix left right, site, meaning, h => by
    simp only [Input.denotePredicate, Option.or_eq_some_iff] at h ⊢
    rcases h with h | ⟨h0, h⟩
    · exact .inl h
    · refine .inr ⟨h0, ?_⟩
      split at h
      · rename_i op hop
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
        obtain ⟨l, hl, r, hr, rfl⟩ := h
        exact ⟨l, denotePredicate_mono input mono left hl, r, denotePredicate_mono input mono right hr, rfl⟩
      · cases h
  | .numeral _, _, _, h => by simpa [Input.denotePredicate] using h
  | .postfix _, _, _, h => by simpa [Input.denotePredicate] using h
  | .letIn _ _, _, _, h => by simpa [Input.denotePredicate] using h

theorem checkDefinition_of_spec (input : SpecApplyInput) :
    ∀ (fuel : Nat) (id : BindingId) (p : DataElab.Temporal.Predicate signature),
      input.safety.checkDefinition fuel id p = true → input.checkDefinition fuel id p = true
  | 0, _, _, h => by simp [SpecInput.checkDefinition] at h
  | fuel + 1, id, p, h => by
    simp only [SpecInput.checkDefinition] at h
    split at h
    · cases h
    · rename_i body hbody
      split at h
      · cases h
      · rename_i shape hshape
        simp only [SpecApplyInput.checkDefinition, hbody, read_of_shape body hshape, SpecApplyInput.checkBody]
        exact checkPredicate_mono body (checkDefinition_of_spec input fuel) shape h

theorem denoteDefinition_of_spec {ops : DataOperations V} {B : Booleans V} (input : SpecApplyInput) :
    ∀ (fuel : Nat) (id : BindingId) (meaning : Meaning V),
      input.safety.denoteDefinition ops B rigid fuel id = some meaning →
      input.denoteDefinition ops B rigid fuel id = some meaning
  | 0, _, _, h => by simp [SpecInput.denoteDefinition] at h
  | fuel + 1, id, meaning, h => by
    simp only [SpecInput.denoteDefinition] at h
    split at h
    · cases h
    · rename_i body hbody
      split at h
      · cases h
      · rename_i shape hshape
        simp only [SpecApplyInput.denoteDefinition, hbody, read_of_shape body hshape, SpecApplyInput.denoteBody]
        exact denotePredicate_mono rigid body (denoteDefinition_of_spec input fuel) shape h

theorem certifies_of_spec (input : SpecApplyInput) {form : DataElab.Temporal.Form signature}
    (h : input.safety.certifies form = true) : input.certifies form = true := by
  unfold SpecInput.certifies at h
  split at h
  · simp only [Bool.and_eq_true] at h
    simp only [SpecApplyInput.certifies, Bool.and_eq_true]
    exact ⟨⟨checkDefinition_of_spec input _ _ _ h.1.1, checkDefinition_of_spec input _ _ _ h.1.2⟩, h.2⟩
  · cases h

theorem denoteParts_of_spec {ops : DataOperations V} {B : Booleans V} (input : SpecApplyInput)
    {parts : Meaning V × Meaning V × List (Meaning V)}
    (h : input.safety.denoteParts ops B rigid = some parts) : input.denoteParts ops B rigid = some parts := by
  simp only [SpecInput.denoteParts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨init, hi, next, hn, observation, ho, rfl⟩ := h
  simp [SpecApplyInput.denoteParts, denoteDefinition_of_spec rigid input _ _ _ hi,
    denoteDefinition_of_spec rigid input _ _ _ hn, ho]

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecApply

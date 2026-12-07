module

public import Silmaril.Logic.Temporal.TLA.PassReference.Defs

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (ops : DataOperations V) (B : Booleans V)
  (external : ExternalInterpretation V signature) (rigid : BindingId → V)

theorem lookup_agrees {env : List (BindingId × Term signature)} {senv : List (BindingId × Meaning V)}
    (agree : Agrees ops B external rigid env senv) (id : BindingId) :
    match env.lookup id, senv.lookup id with
    | some term, some meaning => Evaluates ops B external rigid term meaning
    | none, none => True
    | _, _ => False := by
  induction agree with
  | nil => simp [List.lookup]
  | @cons key term meaning _ _ head _ ih =>
    by_cases h : id = key
    · subst h; simpa [List.lookup] using head
    · have hb : (id == key) = false := by simpa using h
      simpa [List.lookup, hb] using ih

theorem leaf_evaluates (leaf : Leaf) {term : Term signature} (lowered : leaf.lower signature = some term) :
    Evaluates ops B external rigid term (leaf.denote B rigid) := by
  intro current next witnesses
  cases leaf with
  | boolean value =>
    cases lowered; cases value <;> simp [Term.eval, Leaf.denote]
  | «variable» id => cases lowered; simp [Term.eval, Leaf.denote]
  | constant id =>
    simp only [Leaf.lower] at lowered
    split at lowered
    · cases lowered; simp [Term.eval, Leaf.denote]
    · cases lowered

theorem lower_denote (input : Input) (shape : Shape) :
    ∀ {env : List (BindingId × Term signature)} {senv : List (BindingId × Meaning V)} {site : Site}
      {term : Term signature}, Agrees ops B external rigid env senv →
      input.lower env site shape = some term →
      ∃ meaning, input.denote ops B rigid senv site shape = some meaning ∧
        Evaluates ops B external rigid term meaning := by
  induction shape with
  | name =>
    intro env senv site term agree lowered
    simp only [Input.lower] at lowered
    simp only [Input.denote]
    cases target : input.target site.path with
    | none => simp [target] at lowered
    | some id =>
      simp only [target] at lowered ⊢
      have hl := lookup_agrees ops B external rigid agree id
      cases hle : env.lookup id <;> cases hls : senv.lookup id <;>
        simp only [hle, hls] at hl lowered ⊢
      · cases leaf : input.leaf id with
        | none => simp [leaf] at lowered
        | some leaf' =>
          simp only [leaf, Option.bind_some, Option.map_some] at lowered ⊢
          exact ⟨_, rfl, leaf_evaluates ops B external rigid leaf' lowered⟩
      · cases lowered; exact ⟨_, rfl, hl⟩
  | numeral value =>
    intro env senv site term agree lowered
    simp only [Input.lower] at lowered
    cases lowered
    exact ⟨_, rfl, fun _ _ _ => rfl⟩
  | «postfix» operand ih =>
    intro env senv site term agree lowered
    simp only [Input.lower] at lowered
    simp only [Input.denote]
    split at lowered
    · obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp lowered
      obtain ⟨meaning, hmeaning, ev⟩ := ih agree hinner
      simp only [hmeaning, Option.map_some]
      refine ⟨_, rfl, fun current next witnesses => ?_⟩
      simp only [Term.eval]
      exact ev next next witnesses
    · cases lowered
  | «prefix» operand ih =>
    intro env senv site term agree lowered
    simp only [Input.lower] at lowered
    simp only [Input.denote]
    split at lowered
    · obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp lowered
      obtain ⟨meaning, hmeaning, ev⟩ := ih agree hinner
      simp only [hmeaning, Option.map_some]
      refine ⟨_, rfl, fun current next witnesses => ?_⟩
      simp only [Term.eval, Booleans.negate]
      rw [ev current next witnesses]
    · cases lowered
  | «infix» left right ihl ihr =>
    intro env senv site term agree lowered
    simp only [Input.lower, Option.bind_eq_bind] at lowered
    simp only [Input.denote, Option.bind_eq_bind]
    obtain ⟨l, hl, lowered⟩ := Option.bind_eq_some_iff.mp lowered
    obtain ⟨r, hr, lowered⟩ := Option.bind_eq_some_iff.mp lowered
    obtain ⟨ml, hml, evl⟩ := ihl agree hl
    obtain ⟨mr, hmr, evr⟩ := ihr agree hr
    simp only [hml, hmr, Option.bind_some]
    split at lowered
    · rename_i negated _
      cases lowered
      refine ⟨_, rfl, fun current next witnesses => ?_⟩
      simp only [Term.eval, evl current next witnesses, evr current next witnesses]
    · rename_i op _
      cases lowered
      refine ⟨_, rfl, fun current next witnesses => ?_⟩
      simp only [Term.eval, evl current next witnesses, evr current next witnesses]
    · cases lowered
  | letIn definition body ihd ihb =>
    intro env senv site term agree lowered
    simp only [Input.lower, Option.bind_eq_bind] at lowered
    simp only [Input.denote, Option.bind_eq_bind]
    obtain ⟨d, hd, lowered⟩ := Option.bind_eq_some_iff.mp lowered
    obtain ⟨md, hmd, evd⟩ := ihd agree hd
    simp only [hmd, Option.bind_some]
    exact ihb (Agrees.cons evd agree) lowered

theorem sameCore_eq : ∀ {a b : Term signature}, Term.sameCore a b = true → a = b
  | a, b, h => by
    cases a with
    | rigid _ | flexible _ | boolean _ | numeral _ =>
      cases b <;> simp [Term.sameCore] at h <;> rw [h]
    | prime _ a =>
      cases b <;> simp only [Term.sameCore, Bool.and_eq_true, beq_iff_eq] at h <;>
        first | rw [h.1, sameCore_eq h.2] | cases h
    | «not» a =>
      cases b <;> simp only [Term.sameCore] at h <;> first | rw [sameCore_eq h] | cases h
    | eq _ a b' =>
      cases b <;> simp only [Term.sameCore, Bool.and_eq_true, beq_iff_eq] at h <;>
        first | rw [h.1.1, sameCore_eq h.1.2, sameCore_eq h.2] | cases h
    | logic _ a b' =>
      cases b <;> simp only [Term.sameCore, Bool.and_eq_true, beq_iff_eq] at h <;>
        first | rw [h.1.1, sameCore_eq h.1.2, sameCore_eq h.2] | cases h
    | _ => simp [Term.sameCore] at h

theorem certifies_lowerBody {input : Input} {term : Term signature}
    (certified : input.certifies term = true) : input.lowerBody = some term := by
  unfold Input.certifies at certified
  split at certified
  · rename_i lowered h; rw [h, sameCore_eq certified]
  · cases certified

theorem certifies_denote {input : Input} {term : Term signature}
    (certified : input.certifies term = true) :
    ∃ meaning, input.denoteBody ops B rigid = some meaning ∧ Evaluates ops B external rigid term meaning := by
  have lowered := certifies_lowerBody certified
  unfold Input.lowerBody at lowered
  unfold Input.denoteBody
  obtain ⟨shape, hshape, lowered⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨meaning, hmeaning, ev⟩ := lower_denote ops B external rigid input shape Agrees.nil lowered
  exact ⟨meaning, by rw [hshape, Option.bind_some, hmeaning], ev⟩

theorem eval_denote {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedAction registry signature id) (endpoints : Endpoints.EndpointValuation V) :
    ∃ meaning, denoteDefinition ops B endpoints.rigid registry id = some meaning ∧
      certified.action.eval ops B external endpoints = meaning endpoints.source endpoints.target := by
  obtain ⟨meaning, hmeaning, ev⟩ :=
    certifies_denote ops B external endpoints.rigid certified.certified
  refine ⟨meaning, ?_, ev _ _ _⟩
  rw [denoteDefinition, certified.selected, Option.bind_some, hmeaning]

theorem lowerActionCertified_fst (registry : CheckedRegistry)
    (externalLevels : Levels.ExternalLevels) (maxDepth : Nat) (id : BindingId) :
    (lowerActionCertified registry externalLevels signature maxDepth id).map Prod.fst =
      Endpoints.lowerAction registry externalLevels signature maxDepth id := by
  unfold lowerActionCertified
  cases Endpoints.lowerAction registry externalLevels signature maxDepth id <;> rfl

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference

module

public import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms
public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecCallFair
import Silmaril.Logic.Temporal.TLA.Thms

/-! # One certified specification with call operands and fairness is the reference formula

For every resolved input, compiled form and interpretation of a single
definition `Init /\ [][Next]_sub /\ F₁ /\ … /\ Fₖ` (infix or bulleted) whose
`Init`, `Next` and fairness actions are names or direct first-order calls:

* The safety part: `SpecCallInput.parts_eq_partsAt` (`SpecCallInput.parts` is
  the site reader used here, at the body), and the unchanged
  `SpecCallInput.certifies_toFormula` at its base.
* The clauses: the unchanged `FairApplyInput.certifiesClause_toFormula` and
  `certifiesItems_toFormula` in `SpecCallFairInput.fair`, whose call scope is
  the safety part's (`SpecCallFairInput.fair_calls`) and whose named actions
  read the safety part's module definitions (`fair_actions`).
* The formula: `SpecCallFairInput.certifies_toFormula`,
  `CertifiedSpecCallFair.toFormula_eq` (the unchanged `fairClausesSpec`) and
  `sat_iff`; `certifiesBullets_toFormula`, `CertifiedSpecCallFairBullets.toFormula_eq`
  (`callBulletsSpec`) and `sat_iff`; `callBulletsSpec_sat_iff` (the two
  layouts hold on the same behaviors); `sat_safety` (a certified formula
  implies its safety part); stuttering invariance; the entry points return the
  compiled result unchanged.

The parser, the resolver, the level check and the compiled lowering are not
proved here. -/

public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

/-! ## The delegated readers and checks -/

/-- `SpecCallInput.parts` is the site reader `partsAt` at the body. -/
theorem SpecCallInput.parts_eq_partsAt (spec : Input) :
    SpecCallInput.parts spec = SpecCallInput.partsAt spec (spec.home.child .body) spec.body :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecCallFair.parts_eq_partsAt spec

/-- The clauses' calls are applied in the safety part's `CallScope`. -/
theorem SpecCallFairInput.fair_calls (input : SpecCallFairInput) : input.fair.calls = input.safety.scope := rfl

/-- A clause's named action reads the module definitions that the safety part's
named operands read, with the selected definition's reference table. -/
theorem SpecCallFairInput.fair_actions (input : SpecCallFairInput) :
    input.fair.actions = input.safety.bodies.safety := rfl

/-- With no clause left, the infix walk is the unchanged `SpecCallInput` check. -/
theorem SpecCallFairInput.certifiesRev_nil (input : SpecCallFairInput) (form : DataElab.Temporal.Form signature) :
    input.certifiesRev [] form = input.safety.certifies form := rfl

/-! ## The infix chain -/

theorem SpecCallFairInput.certifies_toFormula {input : SpecCallFairInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecCallFair.certifies_toFormula I rigid certified

theorem CertifiedSpecCallFair.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCallFair registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteSpecCallFair I.data I.booleans rigid registry id =
        some (fairClausesSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecCallFair.toFormula_eq I rigid certified

/-- The safety part of the reference meanings, and for each clause its premise
on its own nonstuttering `ENABLED ⟨Aᵢ⟩_eᵢ` forcing recurrent `⟨Aᵢ⟩_eᵢ` steps. -/
theorem CertifiedSpecCallFair.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCallFair registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) := by
  obtain ⟨init, next, observation, clauses, parts, _, equal⟩ := certified.toFormula_eq I rigid
  exact ⟨init, next, observation, clauses, parts, by rw [equal]; exact fairClausesSpec_sat_iff _ _ _ _ _ σ⟩

theorem CertifiedSpecCallFair.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCallFair registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerSpecCallFairCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerSpecCallFairCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerSpecCallFairCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

/-! ## The bulleted list -/

/-- The bulleted reference formula holds on the behaviors of the infix one. -/
theorem callBulletsSpec_sat_iff (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (callBulletsSpec B init next observation clauses).Sat σ ↔
      (fairClausesSpec B init next observation clauses).Sat σ :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecCallFair.callBulletsSpec_sat_iff B init next observation clauses σ

theorem SpecCallFairInput.certifiesBullets_toFormula {input : SpecCallFairInput}
    {form : DataElab.Temporal.Form signature} (certified : input.certifiesBullets form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = callBulletsSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecCallFair.certifiesBullets_toFormula I rigid certified

theorem CertifiedSpecCallFairBullets.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCallFairBullets registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteSpecCallFairBullets I.data I.booleans rigid registry id =
        some (callBulletsSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = callBulletsSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecCallFair.bullets_toFormula_eq I rigid certified

/-- The same statement as `CertifiedSpecCallFair.sat_iff`. -/
theorem CertifiedSpecCallFairBullets.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCallFairBullets registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) := by
  obtain ⟨init, next, observation, clauses, parts, _, equal⟩ := certified.toFormula_eq I rigid
  refine ⟨init, next, observation, clauses, parts, ?_⟩
  rw [equal, callBulletsSpec_sat_iff]
  exact fairClausesSpec_sat_iff _ _ _ _ _ σ

theorem CertifiedSpecCallFairBullets.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCallFairBullets registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerSpecCallFairBulletsCertified_fst (registry : CheckedRegistry)
    (externalLevels : Levels.ExternalLevels) (maxDepth : Nat) (id : BindingId) :
    (lowerSpecCallFairBulletsCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerSpecCallFairBulletsCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

/-! ## The safety part -/

/-- A behavior satisfying a certified formula satisfies its safety part. -/
theorem CertifiedSpecCallFair.sat_safety {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCallFair registry signature id) {σ : Behavior (BindingId → V)}
    (sat : (certified.formula.toFormula I rigid).Sat σ) :
    ∃ init next observation, certified.input.safety.denoteParts I.data I.booleans rigid =
      some (init, next, observation) ∧ (safety I.booleans init next observation).Sat σ := by
  obtain ⟨init, next, observation, clauses, parts, equal⟩ := certified.sat_iff I rigid σ
  cases hs : certified.input.safety.denoteParts I.data I.booleans rigid with
  | none => simp [SpecCallFairInput.denoteParts, hs] at parts
  | some triple =>
    obtain ⟨init', next', observation'⟩ := triple
    cases hc : certified.input.fair.denoteClauses I.data I.booleans rigid certified.input.clauses with
    | none => simp [SpecCallFairInput.denoteParts, hs, hc] at parts
    | some clauses' =>
      simp only [SpecCallFairInput.denoteParts, hs, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at parts
      obtain ⟨rfl, rfl, rfl, -⟩ := parts
      exact ⟨init', next', observation', rfl, (equal.mp sat).1⟩

end Silmaril.Logic.Temporal.TLA.PassReference

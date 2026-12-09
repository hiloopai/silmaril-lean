module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairClauses
import Silmaril.Logic.Temporal.TLA.Thms

/-! # A certified compiled conjunction of fairness clauses is the reference formula

For every resolved input, compiled form and interpretation, not only for
fixtures, on the admitted shape `Safe /\ F₁ /\ … /\ Fₙ` (left-nested, each `Fᵢ`
a `WF` or `SF` clause of a named action):

* `FairClausesInput.certifies_toFormula`: a compiled form the check accepts is,
  as a Core formula, exactly `fairClausesSpec` of the input's reference
  meanings of `Init`, `Next`, the box subscript and each clause.
* `CertifiedFairClauses.toFormula_eq`: a certified compiled formula is
  `denoteFairClauses` of its registry and definition.
* `fairClausesSpec_sat_iff`: the reference formula holds exactly when the
  safety part holds and **every** clause holds, each with its own fairness
  premise on its own nonstuttering `fairEnabled` (some successor is an `Aᵢ`
  step that changes `eᵢ`) forcing recurrent `fairStep`s of its own action.
* `CertifiedFairClauses.sat_iff`: the two above composed.
* Singleton compatibility with `Fairness`: `fairClausesSpec_singleton` (the
  one-clause reference formula is `fairSpec`, by `rfl`),
  `FairClausesInput.certifies_ofFair` (the one-clause check is
  `FairInput.certifies`), `FairClausesInput.ofRegistry_ofFair` (a definition
  `FairInput.ofRegistry` reads is read as its one-clause list), and
  `CertifiedFair.toFairClauses`.
* `lowerFairClausesCertified_fst`: the certified entry point returns exactly
  the compiled result of `DataElab.Temporal.lowerFormula`.

For the bulleted list `/\ Safe /\ F₁ … /\ Fₙ` (`CertifiedFairBullets`):

* `FairClausesInput.certifiesBullets_toFormula` and
  `CertifiedFairBullets.toFormula_eq`: a certified compiled list is exactly
  `fairBulletsSpec`, the right-nested conjunction closed by `TRUE`, of the
  input's reference meanings.
* `fairBulletsConj_sat_iff_fairClausesConj`: that formula holds exactly when
  the infix chain `fairClausesConj` of the same parts holds. The two are not
  equal as terms.
* `CertifiedFairBullets.sat_iff`: the same safety-and-every-clause statement
  as `CertifiedFairClauses.sat_iff`.
* `CertifiedFairBullets.sat_iff_clauses`: a certified list and a certified
  infix chain with the same reference parts hold on the same behaviors.
* `lowerFairBulletsCertified_fst`: the entry point returns exactly the
  compiled result of `DataElab.Temporal.lowerFormula`.

The parser, the resolver, the level check, the compiled lowering and any
exporter are not proved here. The certificate reads their outputs. -/

public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

theorem FairClausesInput.certifies_toFormula {input : FairClausesInput}
    {form : DataElab.Temporal.Form signature} (certified : input.certifies form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.certifies_toFormula I rigid certified

theorem CertifiedFairClauses.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairClauses registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairClauses I.data I.booleans rigid registry id =
        some (fairClausesSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.toFormula_eq I rigid certified

/-- A left-grouped conjunction holds exactly when its base and every clause hold. -/
theorem fairClausesConj_sat_iff (B : Booleans V) (base : Formula (BindingId → V))
    (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (fairClausesConj B base clauses).Sat σ ↔ base.Sat σ ∧ ∀ clause ∈ clauses, (clause.formula B).Sat σ :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.fairClausesConj_sat_iff B σ base clauses

/-- The all-clauses satisfaction theorem: the safety part, and for each clause
its own premise on its own nonstuttering `ENABLED ⟨Aᵢ⟩_eᵢ` forcing recurrent
`⟨Aᵢ⟩_eᵢ` steps. -/
theorem fairClausesSpec_sat_iff (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (fairClausesSpec B init next observation clauses).Sat σ ↔
      (safety B init next observation).Sat σ ∧
        ∀ clause ∈ clauses,
          (fairPremise clause.kind fun j => fairEnabled B clause.action clause.observation (σ j)) →
            ∀ i, ∃ j, i ≤ j ∧ fairStep B clause.action clause.observation (σ j) (σ (j + 1)) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.fairClausesSpec_sat_iff B init next observation clauses σ

theorem CertifiedFairClauses.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairClauses registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.sat_iff I rigid certified σ

theorem CertifiedFairClauses.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairClauses registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

/-! ## The one-clause case is the `Fairness` certificate -/

theorem fairClausesSpec_singleton (B : Booleans V) (kind : Surface.Fairness) (init next : Meaning V)
    (observation : List (Meaning V)) (action : Meaning V) (fairObservation : List (Meaning V)) :
    fairClausesSpec B init next observation [⟨kind, action, fairObservation⟩] =
      fairSpec B kind init next observation action fairObservation :=
  rfl

theorem FairClausesInput.certifies_ofFair (input : FairInput) (form : DataElab.Temporal.Form signature) :
    (FairClausesInput.ofFair input).certifies form = input.certifies form :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.certifies_ofFair input form

theorem FairClausesInput.parts_ofFair {spec : Input} {safe action : BindingId} {kind : Surface.Fairness}
    {subscript : List (Site × Shape)} (h : FairInput.parts spec = some (safe, kind, action, subscript)) :
    FairClausesInput.parts spec = some (safe, [⟨kind, action, subscript⟩]) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.parts_ofFair h

theorem FairClausesInput.ofRegistry_ofFair {registry : CheckedRegistry} {id : BindingId} {input : FairInput}
    (h : FairInput.ofRegistry registry id = some input) :
    FairClausesInput.ofRegistry registry id = some (FairClausesInput.ofFair input) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.ofRegistry_ofFair h

/-- Every `Fairness` certificate is a one-clause certificate of the same
compiled formula. -/
def CertifiedFair.toFairClauses {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFair registry signature id) : CertifiedFairClauses registry signature id :=
  ⟨certified.formula, .ofFair certified.input, FairClausesInput.ofRegistry_ofFair certified.selected,
    (FairClausesInput.certifies_ofFair _ _).trans certified.certified⟩

theorem lowerFairClausesCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerFairClausesCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerFairClausesCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

/-! ## The bulleted list -/

theorem FairClausesInput.certifiesBullets_toFormula {input : FairClausesInput}
    {form : DataElab.Temporal.Form signature} (certified : input.certifiesBullets form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.certifiesBullets_toFormula I rigid certified

theorem CertifiedFairBullets.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairBullets registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairBullets I.data I.booleans rigid registry id =
        some (fairBulletsSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.bullets_toFormula_eq I rigid certified

/-- A bulleted conjunction holds exactly when its base and every clause hold. -/
theorem fairBulletsConj_sat_iff (B : Booleans V) (base : Formula (BindingId → V))
    (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (fairBulletsConj B base clauses).Sat σ ↔ base.Sat σ ∧ ∀ clause ∈ clauses, (clause.formula B).Sat σ :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.fairBulletsConj_sat_iff B base clauses σ

/-- The bulleted list and the infix chain of the same parts hold on the same behaviors. -/
theorem fairBulletsConj_sat_iff_fairClausesConj (B : Booleans V) (base : Formula (BindingId → V))
    (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (fairBulletsConj B base clauses).Sat σ ↔ (fairClausesConj B base clauses).Sat σ :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.fairBulletsConj_sat_iff_fairClausesConj B base clauses σ

theorem fairBulletsSpec_sat_iff_fairClausesSpec (B : Booleans V) (init next : Meaning V)
    (observation : List (Meaning V)) (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (fairBulletsSpec B init next observation clauses).Sat σ ↔
      (fairClausesSpec B init next observation clauses).Sat σ :=
  fairBulletsConj_sat_iff_fairClausesConj B _ clauses σ

theorem CertifiedFairBullets.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairBullets registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.bullets_sat_iff I rigid certified σ

/-- A certified bulleted list and a certified infix chain with the same
reference parts hold on the same behaviors. -/
theorem CertifiedFairBullets.sat_iff_clauses {registry registry' : CheckedRegistry} {id id' : BindingId}
    (bullets : CertifiedFairBullets registry signature id) (chain : CertifiedFairClauses registry' signature id')
    (same : bullets.input.denoteParts I.data I.booleans rigid = chain.input.denoteParts I.data I.booleans rigid)
    (σ : Behavior (BindingId → V)) :
    (bullets.formula.toFormula I rigid).Sat σ ↔ (chain.formula.toFormula I rigid).Sat σ :=
  Proofs.Logic.Temporal.TLA.PassReference.FairClauses.bullets_sat_iff_clauses I rigid bullets chain same σ

theorem CertifiedFairBullets.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairBullets registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerFairBulletsCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerFairBulletsCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerFairBulletsCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

end Silmaril.Logic.Temporal.TLA.PassReference

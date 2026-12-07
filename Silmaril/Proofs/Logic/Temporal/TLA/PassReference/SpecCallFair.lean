module

public import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms
import Silmaril.Logic.Temporal.TLA.Thms

/-! # One specification with call operands and fairness

The safety part read at a site agrees with `SpecCallInput.parts`; a certified
infix chain is `fairClausesSpec` and a certified bulleted list is
`callBulletsSpec` of the reference meanings, through the unchanged
`SpecCallInput.certifies_toFormula` for the safety part and the unchanged
`FairApplyInput` clause theorems for the clauses; the two layouts hold on the
same behaviors. -/

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecCallFair

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

/-! ## The safety part at a site -/

theorem parts_eq_partsAt (spec : Input) :
    SpecCallInput.parts spec = SpecCallInput.partsAt spec (spec.home.child .body) spec.body := by
  unfold SpecCallInput.parts SpecCallInput.partsAt
  split
  · rename_i init next subscript hbody
    simp only [hbody, SpecCallInput.operandsAt]
  · rename_i hbody
    split
    · rename_i init box hinfix
      have operands : SpecCallInput.operandsAt spec (spec.home.child .body) init box = none := by
        unfold SpecCallInput.operandsAt
        split
        · rename_i next subscript
          exact absurd hinfix (hbody _ init next subscript)
        · rfl
      simp [operands]
    · rfl

/-! ## The infix chain -/

theorem certifiesRev_cons {input : SpecCallFairInput} {clause : FairApplyClause}
    {rest : List FairApplyClause} {form : DataElab.Temporal.Form signature}
    (h : input.certifiesRev (clause :: rest) form = true) :
    ∃ left kind p obs, form = .binary .and left (.fairness kind p obs) ∧
      input.fair.certifiesClause clause kind p obs = true ∧ input.certifiesRev rest left = true := by
  cases form <;> try (simp [SpecCallFairInput.certifiesRev] at h; done)
  case binary op l r =>
    cases op <;> cases r <;> simp [SpecCallFairInput.certifiesRev] at h ⊢
    exact ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩

theorem denoteClauses_append (input : FairApplyInput) (xs ys : List FairApplyClause) :
    input.denoteClauses I.data I.booleans rigid (xs ++ ys) =
      (do let a ← input.denoteClauses I.data I.booleans rigid xs
          let b ← input.denoteClauses I.data I.booleans rigid ys
          return a ++ b) := by
  simp only [FairApplyInput.denoteClauses, List.mapM_append]

theorem certifiesRev_toFormula (input : SpecCallFairInput) :
    ∀ (rev : List FairApplyClause) (form : DataElab.Temporal.Form signature),
      input.certifiesRev rev form = true →
      ∃ init next observation clauses,
        input.safety.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
        input.fair.denoteClauses I.data I.booleans rigid rev.reverse = some clauses ∧
        form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses
  | [], form, certified => by
    obtain ⟨init, next, observation, hparts, hsafe⟩ := SpecCallInput.certifies_toFormula I rigid certified
    exact ⟨init, next, observation, [], hparts, rfl, hsafe⟩
  | clause :: rest, form, certified => by
    obtain ⟨left, kind, p, obs, rfl, hclause, hrest⟩ := certifiesRev_cons certified
    obtain ⟨meaning, hm, hformula⟩ := FairApplyInput.certifiesClause_toFormula I rigid hclause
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

theorem certifies_toFormula {input : SpecCallFairInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, hclauses, heq⟩ :=
    certifiesRev_toFormula I rigid input _ form certified
  rw [List.reverse_reverse] at hclauses
  exact ⟨init, next, observation, clauses, by simp [SpecCallFairInput.denoteParts, hparts, hclauses], heq⟩

theorem toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCallFair registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteSpecCallFair I.data I.booleans rigid registry id =
        some (fairClausesSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, heq⟩ := certifies_toFormula I rigid certified.certified
  refine ⟨init, next, observation, clauses, hparts, ?_, heq⟩
  simp [denoteSpecCallFair, certified.selected, SpecCallFairInput.denote, hparts]

/-! ## The bulleted list -/

theorem callBulletsSpec_sat_iff (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (callBulletsSpec B init next observation clauses).Sat σ ↔
      (fairClausesSpec B init next observation clauses).Sat σ := by
  rw [fairClausesSpec, fairClausesConj_sat_iff]
  show _ ∧ (fairBulletsConj B _ clauses).Sat σ ↔ (_ ∧ _) ∧ _
  rw [fairBulletsConj_sat_iff, and_assoc]
  rfl

theorem certifiesBullets_junction {input : SpecCallFairInput} {form : DataElab.Temporal.Form signature}
    (h : input.certifiesBullets form = true) :
    ∃ init box items, form = .junction .conjunction (init :: box :: items) ∧
      input.safety.certifies (.binary .and init box) = true ∧
      input.fair.certifiesItems input.clauses items = true := by
  cases form <;> try (simp [SpecCallFairInput.certifiesBullets] at h; done)
  case junction kind items =>
    cases kind
    · rcases items with _ | ⟨init, _ | ⟨box, items⟩⟩ <;> simp [SpecCallFairInput.certifiesBullets] at h ⊢
      exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩
    · simp [SpecCallFairInput.certifiesBullets] at h

theorem certifiesBullets_toFormula {input : SpecCallFairInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifiesBullets form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = callBulletsSpec I.booleans init next observation clauses := by
  obtain ⟨initForm, boxForm, items, rfl, hsafe, hitems⟩ := certifiesBullets_junction certified
  obtain ⟨init, next, observation, hparts, hformula⟩ := SpecCallInput.certifies_toFormula I rigid hsafe
  obtain ⟨clauses, hclauses, hjunction⟩ := FairApplyInput.certifiesItems_toFormula I rigid _ _ _ hitems
  refine ⟨init, next, observation, clauses, by simp [SpecCallFairInput.denoteParts, hparts, hclauses], ?_⟩
  -- The safety check saw the first two items as one conjunction; split its formula.
  have split : Formula.conj (initForm.toFormula I rigid) (boxForm.toFormula I rigid) =
      safety I.booleans init next observation := hformula
  simp only [safety, Formula.conj.injEq] at split
  show DataElab.Temporal.Form.binaryFormula .and (initForm.toFormula I rigid)
    (DataElab.Temporal.Form.binaryFormula .and (boxForm.toFormula I rigid)
      (DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid
        (fun _ => (Operations.base (fragment := .core) I.data).enum []) id)) = _
  rw [split.1, split.2, hjunction]
  rfl

theorem bullets_toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCallFairBullets registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteSpecCallFairBullets I.data I.booleans rigid registry id =
        some (callBulletsSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = callBulletsSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, heq⟩ := certifiesBullets_toFormula I rigid certified.certified
  refine ⟨init, next, observation, clauses, hparts, ?_, heq⟩
  simp [denoteSpecCallFairBullets, certified.selected, SpecCallFairInput.denoteBullets, hparts]

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecCallFair

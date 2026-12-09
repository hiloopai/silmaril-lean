module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Thms
import Silmaril.Logic.Temporal.TLA.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairClauses

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

theorem sameFairness_eq {a b : Surface.Fairness} (h : sameFairness a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- One certified clause is the Core clause of its reference meanings. -/
theorem certifiesClause_toFormula {input : FairClausesInput} {clause : FairClause} {kind : Surface.Fairness}
    {p : DataElab.Temporal.Predicate signature} {obs : DataElab.Temporal.Observation signature}
    (certified : input.certifiesClause clause kind p obs = true) :
    ∃ meaning : FairMeaning V,
      input.denoteClauses I.data I.booleans rigid [clause] = some [meaning] ∧
      (DataElab.Temporal.Form.fairness kind p obs).toFormula I rigid = meaning.formula I.booleans := by
  unfold FairClausesInput.certifiesClause at certified
  simp only [Bool.and_eq_true] at certified
  obtain ⟨⟨ck, ca⟩, co⟩ := certified
  obtain ⟨action, ha, eva⟩ := SpecInput.checkDefinition_denote I rigid input.actions _ _ ca
  obtain ⟨observation, ho, evo⟩ := Input.checkObservation_denote I rigid input.spec _ co
  refine ⟨⟨clause.kind, action, observation⟩, by
    simp [FairClausesInput.denoteClauses, ha, ho], ?_⟩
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

theorem denoteClauses_append (input : FairClausesInput) (xs ys : List FairClause) :
    input.denoteClauses I.data I.booleans rigid (xs ++ ys) =
      (do let a ← input.denoteClauses I.data I.booleans rigid xs
          let b ← input.denoteClauses I.data I.booleans rigid ys
          return a ++ b) := by
  simp only [FairClausesInput.denoteClauses, List.mapM_append]

theorem fairClausesConj_append (B : Booleans V) (base : Formula (BindingId → V))
    (clauses : List (FairMeaning V)) (clause : FairMeaning V) :
    fairClausesConj B base (clauses ++ [clause]) = .conj (fairClausesConj B base clauses) (clause.formula B) := by
  simp [fairClausesConj, List.foldl_append]

/-- A clause list with a head certifies only a conjunction whose right
operand is a fairness clause. -/
theorem certifiesRev_cons {input : FairClausesInput} {clause : FairClause}
    {rest : List FairClause} {form : DataElab.Temporal.Form signature}
    (h : input.certifiesRev (clause :: rest) form = true) :
    ∃ left kind p obs, form = .binary .and left (.fairness kind p obs) ∧
      input.certifiesClause clause kind p obs = true ∧ input.certifiesRev rest left = true := by
  cases form <;> try (simp [FairClausesInput.certifiesRev] at h; done)
  case binary op l r =>
    cases op <;> cases r <;> simp [FairClausesInput.certifiesRev] at h ⊢
    exact ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩

theorem certifiesRev_toFormula (input : FairClausesInput) :
    ∀ (rev : List FairClause) (form : DataElab.Temporal.Form signature),
      input.certifiesRev rev form = true →
      ∃ init next observation clauses,
        input.safety.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
        input.denoteClauses I.data I.booleans rigid rev.reverse = some clauses ∧
        form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses
  | [], form, certified => by
    unfold FairClausesInput.certifiesRev at certified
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
      simp only [fairClausesSpec, fairClausesConj_append]
      rfl

theorem certifies_toFormula {input : FairClausesInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, hclauses, heq⟩ :=
    certifiesRev_toFormula I rigid input _ form certified
  rw [List.reverse_reverse] at hclauses
  exact ⟨init, next, observation, clauses, by simp [FairClausesInput.denoteParts, hparts, hclauses], heq⟩

theorem toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairClauses registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairClauses I.data I.booleans rigid registry id =
        some (fairClausesSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, heq⟩ := certifies_toFormula I rigid certified.certified
  refine ⟨init, next, observation, clauses, hparts, ?_, heq⟩
  simp [denoteFairClauses, certified.selected, FairClausesInput.denote, hparts]

theorem fairClausesConj_sat_iff (B : Booleans V) (σ : Behavior (BindingId → V)) :
    ∀ (base : Formula (BindingId → V)) (clauses : List (FairMeaning V)),
      (fairClausesConj B base clauses).Sat σ ↔ base.Sat σ ∧ ∀ clause ∈ clauses, (clause.formula B).Sat σ
  | base, [] => by simp [fairClausesConj]
  | base, clause :: rest => by
    have := fairClausesConj_sat_iff B σ (.conj base (clause.formula B)) rest
    simp only [fairClausesConj, List.foldl_cons] at this ⊢
    rw [this]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨b, c⟩, r⟩ => ⟨b, c, r⟩, fun ⟨b, c, r⟩ => ⟨⟨b, c⟩, r⟩⟩

theorem fairClausesSpec_sat_iff (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (fairClausesSpec B init next observation clauses).Sat σ ↔
      (safety B init next observation).Sat σ ∧
        ∀ clause ∈ clauses,
          (fairPremise clause.kind fun j => fairEnabled B clause.action clause.observation (σ j)) →
            ∀ i, ∃ j, i ≤ j ∧ fairStep B clause.action clause.observation (σ j) (σ (j + 1)) := by
  rw [fairClausesSpec, fairClausesConj_sat_iff]
  simp only [FairMeaning.formula, fairClause_sat_iff]

theorem sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairClauses registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) := by
  obtain ⟨init, next, observation, clauses, parts, _, equal⟩ := toFormula_eq I rigid certified
  exact ⟨init, next, observation, clauses, parts, by rw [equal]; exact fairClausesSpec_sat_iff _ _ _ _ _ σ⟩

theorem certifies_ofFair (input : FairInput) (form : DataElab.Temporal.Form signature) :
    (FairClausesInput.ofFair input).certifies form = input.certifies form := by
  unfold FairClausesInput.certifies
  simp only [FairClausesInput.ofFair, List.reverse_cons, List.reverse_nil, List.nil_append]
  cases form <;> try (simp [FairClausesInput.certifiesRev, FairInput.certifies]; done)
  case binary op l r =>
    cases op <;> cases r <;> try (simp [FairClausesInput.certifiesRev, FairInput.certifies]; done)
    simp only [FairClausesInput.certifiesRev, FairInput.certifies, FairClausesInput.certifiesClause,
      FairClausesInput.actions, FairInput.actions]
    cases input.safe == BindingId.declared input.safety.spec.home <;>
      cases sameFairness _ input.kind <;> simp [Bool.and_comm, Bool.and_left_comm]

theorem chain_ref (spec : Input) (site : Site) (name : Surface.OperatorName) :
    FairClausesInput.chain spec site (.ref (.operator name) [] []) = (spec.target site.path).map (·, []) := by
  simp only [FairClausesInput.chain]
  cases spec.target site.path <;> rfl

theorem parts_ofFair {spec : Input} {safe action : BindingId} {kind : Surface.Fairness}
    {subscript : List (Site × Shape)}
    (h : FairInput.parts spec = some (safe, kind, action, subscript)) :
    FairClausesInput.parts spec = some (safe, [⟨kind, action, subscript⟩]) := by
  unfold FairInput.parts at h
  split at h
  · rename_i a n e subscriptExpr b heq
    simp only [Option.bind_eq_bind, Option.pure_def] at h
    unfold FairClausesInput.parts
    rw [heq]
    simp only [FairClausesInput.chain]
    by_cases hop : spec.op (spec.home.child .body).path = some (.logic .and)
    · simp only [hop, ↓reduceIte] at h ⊢
      cases hs : spec.target ((spec.home.child .body).child (.operand 0)).path <;>
        cases ha : spec.target (((spec.home.child .body).child (.operand 1)).child (.operand 1)).path <;>
        cases hsub : Input.subscriptAt (((spec.home.child .body).child (.operand 1)).child (.operand 0))
          subscriptExpr <;> simp [hs, ha, hsub] at h ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp
    · simp [hop] at h
  · cases h

theorem ofRegistry_ofFair {registry : CheckedRegistry} {id : BindingId} {input : FairInput}
    (h : FairInput.ofRegistry registry id = some input) :
    FairClausesInput.ofRegistry registry id = some (FairClausesInput.ofFair input) := by
  unfold FairInput.ofRegistry at h
  unfold FairClausesInput.ofRegistry
  cases hspec : Input.ofRegistry registry id with
  | none => simp [hspec] at h
  | some spec =>
    cases hparts : FairInput.parts spec with
    | none => simp [hspec, hparts] at h
    | some parts =>
      obtain ⟨safe, kind, action, subscript⟩ := parts
      cases safe with
      | builtin b => simp [hspec, hparts] at h
      | declared home =>
        cases hsafety : SpecInput.ofRegistry registry (.declared home) <;>
          by_cases hm : home.moduleId = spec.home.moduleId <;>
          simp [hspec, hparts, parts_ofFair hparts, hsafety, hm] at h ⊢
        subst h
        rfl

/-! ## The bulleted list -/

/-- Certified list items are the clauses' Core formulas, conjoined to the right
and closed by `TRUE`, as `Form.junctionFormulaIn` reads a conjunction list. -/
theorem certifiesItems_toFormula (input : FairClausesInput) :
    ∀ (clauses : List FairClause) (items : List (DataElab.Temporal.Form signature)),
      input.certifiesItems clauses items = true →
      ∃ meanings, input.denoteClauses I.data I.booleans rigid clauses = some meanings ∧
        DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid (fun _ => (Operations.base (fragment := .core) I.data).enum []) id =
          meanings.foldr (fun clause rest => .conj (clause.formula I.booleans) rest) (.state fun _ => True)
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, certified => by simp [FairClausesInput.certifiesItems] at certified
  | _ :: _, [], certified => by simp [FairClausesInput.certifiesItems] at certified
  | clause :: clauses, item :: items, certified => by
    cases item <;> try (simp [FairClausesInput.certifiesItems] at certified; done)
    case fairness kind p obs =>
      simp only [FairClausesInput.certifiesItems, Bool.and_eq_true] at certified
      obtain ⟨meaning, hm, hformula⟩ := certifiesClause_toFormula I rigid certified.1
      obtain ⟨meanings, hms, hitems⟩ := certifiesItems_toFormula input clauses items certified.2
      refine ⟨meaning :: meanings, ?_, ?_⟩
      · rw [show clause :: clauses = [clause] ++ clauses from rfl, denoteClauses_append, hm, hms]
        rfl
      · show DataElab.Temporal.Form.binaryFormula .and
          ((DataElab.Temporal.Form.fairness kind p obs).toFormula I rigid)
          (DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid (fun _ => (Operations.base (fragment := .core) I.data).enum []) id) = _
        rw [hformula, hitems]
        rfl

/-- A bulleted certificate admits only a conjunction list headed by the
certified safety form. -/
theorem certifiesBullets_junction {input : FairClausesInput} {form : DataElab.Temporal.Form signature}
    (h : input.certifiesBullets form = true) :
    ∃ safe items, form = .junction .conjunction (safe :: items) ∧
      input.safe = .declared input.safety.spec.home ∧ input.safety.certifies safe = true ∧
      input.certifiesItems input.clauses items = true := by
  cases form <;> try (simp [FairClausesInput.certifiesBullets] at h; done)
  case junction kind items =>
    cases kind <;> cases items <;> simp [FairClausesInput.certifiesBullets] at h ⊢
    exact ⟨_, _, ⟨rfl, rfl⟩, h.1.1, h.1.2, h.2⟩

theorem certifiesBullets_toFormula {input : FairClausesInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifiesBullets form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses := by
  obtain ⟨safe, items, rfl, -, hsafe, hitems⟩ := certifiesBullets_junction certified
  obtain ⟨init, next, observation, hparts, hformula⟩ := SpecInput.certifies_toFormula I rigid hsafe
  obtain ⟨clauses, hclauses, hjunction⟩ := certifiesItems_toFormula I rigid input _ _ hitems
  refine ⟨init, next, observation, clauses, by simp [FairClausesInput.denoteParts, hparts, hclauses], ?_⟩
  show DataElab.Temporal.Form.binaryFormula .and (safe.toFormula I rigid)
    (DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid (fun _ => (Operations.base (fragment := .core) I.data).enum []) id) = _
  rw [hformula, hjunction]
  rfl

theorem bullets_toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairBullets registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairBullets I.data I.booleans rigid registry id =
        some (fairBulletsSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, heq⟩ := certifiesBullets_toFormula I rigid certified.certified
  refine ⟨init, next, observation, clauses, hparts, ?_, heq⟩
  simp [denoteFairBullets, certified.selected, FairClausesInput.denoteBullets, hparts]

theorem fairBulletsItems_sat_iff (B : Booleans V) (σ : Behavior (BindingId → V)) :
    ∀ clauses : List (FairMeaning V),
      (clauses.foldr (fun clause rest => .conj (clause.formula B) rest)
          (Formula.state fun (_ : BindingId → V) => True)).Sat σ ↔
        ∀ clause ∈ clauses, (clause.formula B).Sat σ
  | [] => by simp [Formula.Sat, Formula.Holds]
  | clause :: rest => by
    have := fairBulletsItems_sat_iff B σ rest
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨c, r⟩ => ⟨c, this.mp r⟩, fun ⟨c, r⟩ => ⟨c, this.mpr r⟩⟩

theorem fairBulletsConj_sat_iff (B : Booleans V) (base : Formula (BindingId → V))
    (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (fairBulletsConj B base clauses).Sat σ ↔ base.Sat σ ∧ ∀ clause ∈ clauses, (clause.formula B).Sat σ :=
  and_congr_right' (fairBulletsItems_sat_iff B σ clauses)

/-- The bulleted conjunction and the infix chain of the same parts hold on the
same behaviors. -/
theorem fairBulletsConj_sat_iff_fairClausesConj (B : Booleans V) (base : Formula (BindingId → V))
    (clauses : List (FairMeaning V)) (σ : Behavior (BindingId → V)) :
    (fairBulletsConj B base clauses).Sat σ ↔ (fairClausesConj B base clauses).Sat σ := by
  rw [fairBulletsConj_sat_iff, fairClausesConj_sat_iff]

theorem bullets_sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairBullets registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) := by
  obtain ⟨init, next, observation, clauses, parts, _, equal⟩ := bullets_toFormula_eq I rigid certified
  refine ⟨init, next, observation, clauses, parts, ?_⟩
  rw [equal, fairBulletsSpec, fairBulletsConj_sat_iff_fairClausesConj, ← fairClausesSpec]
  exact fairClausesSpec_sat_iff _ _ _ _ _ σ

/-- A certified bulleted formula and a certified infix chain whose inputs have
the same reference parts hold on the same behaviors. -/
theorem bullets_sat_iff_clauses {registry registry' : CheckedRegistry} {id id' : BindingId}
    (bullets : CertifiedFairBullets registry signature id) (chain : CertifiedFairClauses registry' signature id')
    (same : bullets.input.denoteParts I.data I.booleans rigid = chain.input.denoteParts I.data I.booleans rigid)
    (σ : Behavior (BindingId → V)) :
    (bullets.formula.toFormula I rigid).Sat σ ↔ (chain.formula.toFormula I rigid).Sat σ := by
  obtain ⟨init, next, observation, clauses, parts, -, equal⟩ := bullets_toFormula_eq I rigid bullets
  obtain ⟨init', next', observation', clauses', parts', -, equal'⟩ := toFormula_eq I rigid chain
  rw [parts, parts'] at same
  cases same
  rw [equal, equal', fairBulletsSpec, fairBulletsConj_sat_iff_fairClausesConj, ← fairClausesSpec]

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairClauses

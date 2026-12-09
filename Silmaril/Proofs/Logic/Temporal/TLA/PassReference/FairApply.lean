module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms
import Silmaril.Logic.Temporal.TLA.Thms
-- `parameterId_inj` unfolds `Site.child`.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairApply

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u v

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

theorem sameFairness_eq {a b : Surface.Fairness} (h : sameFairness a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-! ## Parameters -/

theorem parameterId_inj {home : Site} {i j : Nat} : parameterId home i = parameterId home j ↔ i = j := by
  simp [parameterId, Site.child]

theorem bindParameters_length {α : Type v} (home : Site) :
    ∀ (start : Nat) (values : List α), (bindParameters home start values).length = values.length
  | _, [] => rfl
  | start, _ :: values => by simp [bindParameters, bindParameters_length home (start + 1) values]

/-- Simultaneous substitution: in the environment of a call, parameter `i` is
bound to the `i`-th actual and to nothing else. -/
theorem bindParameters_lookup {α : Type v} (home : Site) :
    ∀ (start : Nat) (values : List α) (i : Nat),
      (bindParameters home start values).lookup (parameterId home (start + i)) = values[i]?
  | _, [], _ => rfl
  | start, value :: values, 0 => by simp [bindParameters]
  | start, value :: values, i + 1 => by
    have hne : (parameterId home (start + (i + 1)) == parameterId home start) = false := by
      simp [parameterId_inj]
    have ih := bindParameters_lookup home (start + 1) values i
    rw [show start + 1 + i = start + (i + 1) by omega] at ih
    simp only [bindParameters, List.lookup, hne, ih, List.getElem?_cons_succ]

/-- Every binding of a call's environment is a parameter of the callee. -/
theorem bindParameters_lookup_other {α : Type v} (home : Site) {id : BindingId}
    (other : ∀ i, id ≠ parameterId home i) :
    ∀ (start : Nat) (values : List α), (bindParameters home start values).lookup id = none
  | _, [] => rfl
  | start, value :: values => by
    have hne : (id == parameterId home start) = false := by simpa using other start
    simp only [bindParameters, List.lookup, hne]
    exact bindParameters_lookup_other home other (start + 1) values

/-- Two lists related pointwise, with equal lengths. -/
inductive Both {α : Type v} {β : Type u} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Both R [] []
  | cons {a b as bs} (head : R a b) (tail : Both R as bs) : Both R (a :: as) (b :: bs)

theorem agrees_bindParameters (home : Site) :
    ∀ (start : Nat) {terms : List (Term signature)} {values : List (Meaning V)},
      Both (Evaluates I.data I.booleans I.external rigid) terms values →
      Agrees I.data I.booleans I.external rigid (bindParameters home start terms) (bindParameters home start values)
  | _, [], [], .nil => Agrees.nil
  | start, _ :: _, _ :: _, .cons head tail => Agrees.cons head (agrees_bindParameters home (start + 1) tail)

theorem mapM_length {α : Type v} {β : Type u} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, _, ys', hys, rfl⟩ := h
    simp [mapM_length hys]

/-! ## Actuals -/

theorem lowerArguments_denote (input : Input) :
    ∀ (arguments : List (Site × Shape)) {terms : List (Term signature)},
      input.lowerArguments arguments = some terms →
      ∃ values, input.denoteArguments I.data I.booleans rigid arguments = some values ∧
        Both (Evaluates I.data I.booleans I.external rigid) terms values
  | [], terms, h => by
    simp [Input.lowerArguments] at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | (site, shape) :: rest, terms, h => by
    simp only [Input.lowerArguments, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨term, hterm, terms', hrest, rfl⟩ := h
    obtain ⟨value, hvalue, ev⟩ :=
      Input.lower_denote I.data I.booleans I.external rigid input shape Agrees.nil hterm
    obtain ⟨values, hvalues, evs⟩ := lowerArguments_denote input rest hrest
    refine ⟨value :: values, ?_, .cons ev evs⟩
    simp only [Input.denoteArguments] at hvalues
    simp [Input.denoteArguments, List.mapM_cons, hvalue, hvalues]

theorem denoteArguments_both {ops : DataOperations V} {B : Booleans V} (input : Input) :
    ∀ {arguments : List (Site × Shape)} {values : List (Meaning V)},
      input.denoteArguments ops B rigid arguments = some values ↔
        Both (fun (argument : Site × Shape) value =>
          input.denote ops B rigid [] argument.1 argument.2 = some value) arguments values
  | [], values => by
    cases values <;> simp [Input.denoteArguments]
    · exact Both.nil
    · intro h; cases h
  | (site, shape) :: rest, values => by
    have ih := @denoteArguments_both ops B input rest
    simp only [Input.denoteArguments] at ih
    cases values with
    | nil =>
      simp only [Input.denoteArguments, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq]
      constructor
      · rintro ⟨_, _, _, _, h⟩; cases h
      · intro h; cases h
    | cons value values =>
      simp only [Input.denoteArguments, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, List.cons.injEq]
      constructor
      · rintro ⟨m, hm, ms, hms, rfl, rfl⟩
        exact .cons hm (ih.mp hms)
      · rintro (_ | ⟨hm, hms⟩)
        exact ⟨value, hm, values, ih.mpr hms, rfl, rfl⟩

theorem both_iff_zip {α : Type v} {β : Type u} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Both R xs ys ↔ xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, R p.1 p.2
  | [], [] => by simp [Both.nil]
  | [], _ :: _ => by simp; intro h; cases h
  | _ :: _, [] => by simp; intro h; cases h
  | x :: xs, y :: ys => by
    have ih := @both_iff_zip α β R xs ys
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro (_ | ⟨head, tail⟩)
      exact ⟨(ih.mp tail).1, head, (ih.mp tail).2⟩
    · rintro ⟨hlen, head, tail⟩
      exact .cons head (ih.mpr ⟨hlen, tail⟩)

/-- The actuals' meanings, one per actual, each denoted at its own site with no
binder in scope. -/
theorem denoteArguments_eq_some {ops : DataOperations V} {B : Booleans V} (input : Input)
    {arguments : List (Site × Shape)} {values : List (Meaning V)} :
    input.denoteArguments ops B rigid arguments = some values ↔
      arguments.length = values.length ∧
        ∀ entry ∈ arguments.zip values, input.denote ops B rigid [] entry.1.1 entry.1.2 = some entry.2 :=
  (denoteArguments_both rigid input).trans both_iff_zip

/-- A meaning that ignores the next state. -/
@[expose] def IsState (meaning : Meaning V) : Prop := ∀ current next next', meaning current next = meaning current next'

theorem lookup_mem {α : Type v} : ∀ {env : List (BindingId × α)} {id : BindingId} {value : α},
    env.lookup id = some value → (id, value) ∈ env
  | [], _, _, h => by cases h
  | (key, entry) :: env, id, value, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      cases h
      simp only [beq_iff_eq] at heq
      subst heq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- A state-level shape denotes a state function when every binder in scope does. -/
theorem denote_state {ops : DataOperations V} {B : Booleans V} (input : Input) :
    ∀ (shape : Shape) {env : List (BindingId × Meaning V)} {site : Site} {meaning : Meaning V},
      shape.isState = true → (∀ entry ∈ env, IsState entry.2) →
      input.denote ops B rigid env site shape = some meaning → IsState meaning
  | .name, env, site, meaning, _, henv, h => by
    simp only [Input.denote] at h
    split at h
    · cases h
    · rename_i id _
      split at h
      · rename_i m hm
        cases h
        exact henv _ (lookup_mem hm)
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨leaf, _, rfl⟩ := h
        intro current next next'
        cases leaf <;> rfl
  | .numeral _, _, _, _, _, _, h => by
    simp only [Input.denote, Option.some.injEq] at h
    subst h
    intro _ _ _
    rfl
  | .postfix _, _, _, _, hstate, _, _ => by simp [Shape.isState] at hstate
  | .prefix operand, env, site, meaning, hstate, henv, h => by
    simp only [Input.denote] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      have := denote_state input operand (by simpa [Shape.isState] using hstate) henv hm
      intro current next next'
      simp only [this current next next']
    · cases h
  | .infix left right, env, site, meaning, hstate, henv, h => by
    simp only [Shape.isState, Bool.and_eq_true] at hstate
    simp only [Input.denote, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, r, hr, h⟩ := h
    have sl := denote_state input left hstate.1 henv hl
    have sr := denote_state input right hstate.2 henv hr
    split at h
    · cases h
      intro current next next'
      simp only [sl current next next', sr current next next']
    · cases h
      intro current next next'
      simp only [sl current next next', sr current next next']
    · cases h
  | .letIn definition body, env, site, meaning, hstate, henv, h => by
    simp only [Shape.isState, Bool.and_eq_true] at hstate
    simp only [Input.denote, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    have sm := denote_state input definition hstate.1 henv hm
    refine denote_state input body hstate.2 ?_ h
    intro entry mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact sm
    · exact henv entry mem

/-! ## The call -/

/-- A lowered call evaluates to the reference meaning of the call: each
actual's term evaluates to its meaning, so the call environments agree
(`agrees_bindParameters`), and `Input.lower_denote` applies to the callee body. -/
theorem scope_lowerCall_denote {scope : CallScope} {callee : BindingId} {arguments : List (Site × Shape)}
    {term : Term signature} (h : scope.lowerCall callee arguments = some term) :
    ∃ meaning, scope.denoteCall I.data I.booleans rigid callee arguments = some meaning ∧
      Evaluates I.data I.booleans I.external rigid term meaning := by
  unfold CallScope.lowerCall at h
  split at h
  · rename_i hall
    cases hc : scope.callee callee with
    | none => simp [hc] at h
    | some entry =>
      obtain ⟨body, arity⟩ := entry
      simp only [hc] at h
      split at h
      · rename_i hlen
        cases ha : scope.caller.lowerArguments (signature := signature) arguments with
        | none => simp [ha] at h
        | some terms =>
          cases hs : Shape.ofSurface body.body with
          | none => simp [ha, hs] at h
          | some shape =>
            simp only [ha, hs] at h
            obtain ⟨values, hvalues, evs⟩ := lowerArguments_denote I rigid scope.caller arguments ha
            have hlength : values.length = arity := by
              rw [← hlen]
              exact mapM_length (f := fun (argument : Site × Shape) =>
                scope.caller.denote I.data I.booleans rigid [] argument.1 argument.2) hvalues
            obtain ⟨m, hdm, evm⟩ := Input.lower_denote I.data I.booleans I.external rigid body shape
              (agrees_bindParameters I rigid body.home 0 evs) h
            refine ⟨m, ?_, evm⟩
            simp [CallScope.denoteCall, hall, hvalues, CallScope.denoteCallWith, hc, hlength, hs, hdm]
      · cases h
  · cases h

theorem lowerCall_denote {input : FairApplyInput} {callee : BindingId} {arguments : List (Site × Shape)}
    {term : Term signature} (h : input.lowerCall callee arguments = some term) :
    ∃ meaning, input.denoteCall I.data I.booleans rigid callee arguments = some meaning ∧
      Evaluates I.data I.booleans I.external rigid term meaning :=
  scope_lowerCall_denote I rigid h

/-- A checked call evaluates to the reference meaning of the call. -/
theorem checkCall_denote (scope : CallScope) {callee : BindingId} {arguments : List (Site × Shape)}
    {p : DataElab.Temporal.Predicate signature} (h : scope.checkCall callee arguments p = true) :
    ∃ meaning, scope.denoteCall I.data I.booleans rigid callee arguments = some meaning ∧
      PredicateEvaluates I rigid p meaning := by
  cases p with
  | data e =>
    simp only [CallScope.checkCall] at h
    split at h
    · rename_i lowered hl
      rw [Term.sameCore_eq h] at hl
      obtain ⟨m, hm, ev⟩ := scope_lowerCall_denote I rigid hl
      exact ⟨m, hm, fun current next witnesses => ev current next witnesses⟩
    · cases h
  | _ => simp [CallScope.checkCall] at h

theorem checkAction_denote (input : FairApplyInput) (action : FairApplyAction)
    {p : DataElab.Temporal.Predicate signature} (h : input.checkAction action p = true) :
    ∃ meaning, input.denoteAction I.data I.booleans rigid action = some meaning ∧
      PredicateEvaluates I rigid p meaning := by
  cases action with
  | named id => exact SpecInput.checkDefinition_denote I rigid input.actions _ _ h
  | call callee arguments => exact checkCall_denote I rigid input.calls h

theorem scope_denoteCall_eq_some {ops : DataOperations V} {B : Booleans V} {scope : CallScope}
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V} :
    scope.denoteCall ops B rigid callee arguments = some meaning ↔
      arguments.all (·.2.isState) = true ∧ ∃ values, scope.caller.denoteArguments ops B rigid arguments = some values ∧
        scope.denoteCallWith ops B rigid callee values = some meaning := by
  unfold CallScope.denoteCall
  split
  · rename_i hall
    simp [hall, Option.bind_eq_some_iff]
  · rename_i hall
    simp [hall]

theorem denoteCall_eq_some {ops : DataOperations V} {B : Booleans V} {input : FairApplyInput}
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V} :
    input.denoteCall ops B rigid callee arguments = some meaning ↔
      arguments.all (·.2.isState) = true ∧ ∃ values, input.spec.denoteArguments ops B rigid arguments = some values ∧
        input.denoteCallWith ops B rigid callee values = some meaning :=
  scope_denoteCall_eq_some rigid

theorem scope_denoteCallWith_eq_some {ops : DataOperations V} {B : Booleans V} {scope : CallScope}
    {callee : BindingId} {values : List (Meaning V)} {meaning : Meaning V} :
    scope.denoteCallWith ops B rigid callee values = some meaning ↔
      ∃ body shape, scope.callee callee = some (body, values.length) ∧ Shape.ofSurface body.body = some shape ∧
        body.denote ops B rigid (bindParameters body.home 0 values) (body.home.child .body) shape = some meaning := by
  unfold CallScope.denoteCallWith
  constructor
  · intro h
    split at h
    · cases h
    · rename_i body arity hc
      split at h
      · rename_i hlen
        split at h
        · cases h
        · rename_i shape hs
          exact ⟨body, shape, hlen ▸ hc, hs, h⟩
      · cases h
  · rintro ⟨body, shape, hc, hs, h⟩
    simp [hc, hs, h]

theorem denoteCallWith_eq_some {ops : DataOperations V} {B : Booleans V} {input : FairApplyInput}
    {callee : BindingId} {values : List (Meaning V)} {meaning : Meaning V} :
    input.denoteCallWith ops B rigid callee values = some meaning ↔
      ∃ body shape, input.callee callee = some (body, values.length) ∧ Shape.ofSurface body.body = some shape ∧
        body.denote ops B rigid (bindParameters body.home 0 values) (body.home.child .body) shape = some meaning :=
  scope_denoteCallWith_eq_some rigid

theorem denoteArguments_state {ops : DataOperations V} {B : Booleans V} (input : Input)
    {arguments : List (Site × Shape)} {values : List (Meaning V)} (hall : arguments.all (·.2.isState) = true)
    (h : input.denoteArguments ops B rigid arguments = some values) : ∀ value ∈ values, IsState value := by
  have pointwise := (denoteArguments_both rigid input).mp h
  clear h
  induction pointwise with
  | nil => intro _ mem; cases mem
  | cons head _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    intro value mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact denote_state rigid input _ hall.1 (by simp) head
    · exact ih hall.2 value mem

/-- The actuals of a call are state functions: the call means the callee's body
with each parameter bound to the current value of its actual. -/
theorem scope_denoteCall_state {ops : DataOperations V} {B : Booleans V} {scope : CallScope}
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V}
    (h : scope.denoteCall ops B rigid callee arguments = some meaning) :
    ∃ functions : List ((BindingId → V) → V),
      scope.caller.denoteArguments ops B rigid arguments = some (functions.map fun f current _ => f current) ∧
      scope.denoteCallWith ops B rigid callee (functions.map fun f current _ => f current) = some meaning := by
  obtain ⟨hall, values, hv, hc⟩ := (scope_denoteCall_eq_some rigid).mp h
  have state := denoteArguments_state rigid scope.caller hall hv
  have heq : (values.map fun (m : Meaning V) => fun current => m current current).map
      (fun f current (_ : BindingId → V) => f current) = values := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id values]
    apply List.map_congr_left
    intro m mem
    funext current next
    exact state m mem current current next
  exact ⟨values.map fun m current => m current current, by rw [heq]; exact hv, by rw [heq]; exact hc⟩

theorem denoteCall_state {ops : DataOperations V} {B : Booleans V} {input : FairApplyInput}
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V}
    (h : input.denoteCall ops B rigid callee arguments = some meaning) :
    ∃ functions : List ((BindingId → V) → V),
      input.spec.denoteArguments ops B rigid arguments = some (functions.map fun f current _ => f current) ∧
      input.denoteCallWith ops B rigid callee (functions.map fun f current _ => f current) = some meaning :=
  scope_denoteCall_state rigid h

/-! ## One clause -/

theorem denoteClauses_append (input : FairApplyInput) (xs ys : List FairApplyClause) :
    input.denoteClauses I.data I.booleans rigid (xs ++ ys) =
      (do let a ← input.denoteClauses I.data I.booleans rigid xs
          let b ← input.denoteClauses I.data I.booleans rigid ys
          return a ++ b) := by
  simp only [FairApplyInput.denoteClauses, List.mapM_append]

theorem certifiesClause_toFormula {input : FairApplyInput} {clause : FairApplyClause}
    {kind : Surface.Fairness} {p : DataElab.Temporal.Predicate signature}
    {obs : DataElab.Temporal.Observation signature}
    (certified : input.certifiesClause clause kind p obs = true) :
    ∃ meaning : FairMeaning V,
      input.denoteClauses I.data I.booleans rigid [clause] = some [meaning] ∧
      (DataElab.Temporal.Form.fairness kind p obs).toFormula I rigid = meaning.formula I.booleans := by
  unfold FairApplyInput.certifiesClause at certified
  simp only [Bool.and_eq_true] at certified
  obtain ⟨⟨ck, ca⟩, co⟩ := certified
  obtain ⟨action, ha, eva⟩ := checkAction_denote I rigid input clause.action ca
  obtain ⟨observation, ho, evo⟩ := Input.checkObservation_denote I rigid input.spec _ co
  refine ⟨⟨clause.kind, action, observation⟩, by
    simp [FairApplyInput.denoteClauses, ha, ho], ?_⟩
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

theorem certifiesRev_cons {input : FairApplyInput} {clause : FairApplyClause}
    {rest : List FairApplyClause} {form : DataElab.Temporal.Form signature}
    (h : input.certifiesRev (clause :: rest) form = true) :
    ∃ left kind p obs, form = .binary .and left (.fairness kind p obs) ∧
      input.certifiesClause clause kind p obs = true ∧ input.certifiesRev rest left = true := by
  cases form <;> try (simp [FairApplyInput.certifiesRev] at h; done)
  case binary op l r =>
    cases op <;> cases r <;> simp [FairApplyInput.certifiesRev] at h ⊢
    exact ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩

theorem certifiesRev_toFormula (input : FairApplyInput) :
    ∀ (rev : List FairApplyClause) (form : DataElab.Temporal.Form signature),
      input.certifiesRev rev form = true →
      ∃ init next observation clauses,
        input.safety.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
        input.denoteClauses I.data I.booleans rigid rev.reverse = some clauses ∧
        form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses
  | [], form, certified => by
    unfold FairApplyInput.certifiesRev at certified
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

theorem certifies_toFormula {input : FairApplyInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, hclauses, heq⟩ :=
    certifiesRev_toFormula I rigid input _ form certified
  rw [List.reverse_reverse] at hclauses
  exact ⟨init, next, observation, clauses, by simp [FairApplyInput.denoteParts, hparts, hclauses], heq⟩

theorem toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApply registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairApply I.data I.booleans rigid registry id =
        some (fairClausesSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, heq⟩ := certifies_toFormula I rigid certified.certified
  refine ⟨init, next, observation, clauses, hparts, ?_, heq⟩
  simp [denoteFairApply, certified.selected, FairApplyInput.denote, hparts]

theorem sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApply registry signature id) (σ : Behavior (BindingId → V)) :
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

theorem certifiesItems_toFormula (input : FairApplyInput) :
    ∀ (clauses : List FairApplyClause) (items : List (DataElab.Temporal.Form signature)),
      input.certifiesItems clauses items = true →
      ∃ meanings, input.denoteClauses I.data I.booleans rigid clauses = some meanings ∧
        DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid
            (fun _ => (Operations.base (fragment := .core) I.data).enum []) id =
          meanings.foldr (fun clause rest => .conj (clause.formula I.booleans) rest) (.state fun _ => True)
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, certified => by simp [FairApplyInput.certifiesItems] at certified
  | _ :: _, [], certified => by simp [FairApplyInput.certifiesItems] at certified
  | clause :: clauses, item :: items, certified => by
    cases item <;> try (simp [FairApplyInput.certifiesItems] at certified; done)
    case fairness kind p obs =>
      simp only [FairApplyInput.certifiesItems, Bool.and_eq_true] at certified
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

theorem certifiesBullets_junction {input : FairApplyInput} {form : DataElab.Temporal.Form signature}
    (h : input.certifiesBullets form = true) :
    ∃ safe items, form = .junction .conjunction (safe :: items) ∧
      input.safe = .declared input.safety.spec.home ∧ input.safety.certifies safe = true ∧
      input.certifiesItems input.clauses items = true := by
  cases form <;> try (simp [FairApplyInput.certifiesBullets] at h; done)
  case junction kind items =>
    cases kind <;> cases items <;> simp [FairApplyInput.certifiesBullets] at h ⊢
    exact ⟨_, _, ⟨rfl, rfl⟩, h.1.1, h.1.2, h.2⟩

theorem certifiesBullets_toFormula {input : FairApplyInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifiesBullets form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses := by
  obtain ⟨safe, items, rfl, -, hsafe, hitems⟩ := certifiesBullets_junction certified
  obtain ⟨init, next, observation, hparts, hformula⟩ := SpecInput.certifies_toFormula I rigid hsafe
  obtain ⟨clauses, hclauses, hjunction⟩ := certifiesItems_toFormula I rigid input _ _ hitems
  refine ⟨init, next, observation, clauses, by simp [FairApplyInput.denoteParts, hparts, hclauses], ?_⟩
  show DataElab.Temporal.Form.binaryFormula .and (safe.toFormula I rigid)
    (DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid
      (fun _ => (Operations.base (fragment := .core) I.data).enum []) id) = _
  rw [hformula, hjunction]
  rfl

theorem bullets_toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApplyBullets registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairApplyBullets I.data I.booleans rigid registry id =
        some (fairBulletsSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses := by
  obtain ⟨init, next, observation, clauses, hparts, heq⟩ := certifiesBullets_toFormula I rigid certified.certified
  refine ⟨init, next, observation, clauses, hparts, ?_, heq⟩
  simp [denoteFairApplyBullets, certified.selected, FairApplyInput.denoteBullets, hparts]

theorem bullets_sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApplyBullets registry signature id) (σ : Behavior (BindingId → V)) :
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

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairApply

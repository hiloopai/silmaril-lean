module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Thms
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Parser
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Proofs

open PaperExamples
open Relation (ReflTransGen)
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
  (FullBeta LC openRec open' openRec_app openRec_abs openRec_bvar
    openRec_fvar open_lc)

local notation:max "v[" n "]" => Term.var n
local infixl:70 " ⬝ " => Term.app
local prefix:65 "ƛ " => Term.lam
local infix:50 " ⟶β* " => ReflTransGen (FullBeta (Var := Nat))

private abbrev tt : CSLibTerm := toCSLib trueTerm
private abbrev ff : CSLibTerm := toCSLib falseTerm
private theorem tt_lc : LC tt := (closed_iff_lc _).mp true_code.2.2
private theorem ff_lc : LC ff := (closed_iff_lc _).mp false_code.2.2
private theorem closure_lc (term : Term) : LC (toCSLib (parserClosure term)) :=
  (closed_iff_lc _).mp (parserClosure_closed term)

private theorem open_closed {expr : CSLibTerm} (h : LC expr) (k : Nat) (value : CSLibTerm) :
    openRec k value expr = expr := open_lc k value expr h

attribute [local simp] toCSLib open' openRec_app openRec_abs openRec_bvar openRec_fvar open_closed
  tt_lc ff_lc closure_lc

private def cons (head tail : CSLibTerm) : CSLibTerm :=
  .abs (.app (.app (.bvar 0) head) tail)

private def select : Nat → CSLibTerm → CSLibTerm
  | 0, env => env.app tt
  | n + 1, env => select n (env.app ff)

private theorem select_lc (n : Nat) {env : CSLibTerm} (h : LC env) : LC (select n env) := by
  induction n generalizing env with
  | zero => exact .app h tt_lc
  | succ n ih => exact ih (.app h ff_lc)

private theorem open_select (n k : Nat) (env value : CSLibTerm) :
    openRec k value (select n env) = select n (openRec k value env) := by
  induction n generalizing env with
  | zero => simp [select]
  | succ n ih => simp [select, ih]

private theorem toCSLib_selectBinding (n : Nat) (env : Term) :
    toCSLib (selectBinding n env) = select n (toCSLib env) := by
  induction n generalizing env <;> simp [selectBinding, select, *]

private def bindings : List Nat → CSLibTerm → CSLibTerm
  | [], env => env
  | x :: xs, env => cons (.fvar x) (bindings xs env)

private theorem cons_lc {head tail : CSLibTerm} (h : LC head) (t : LC tail) :
    LC (cons head tail) := by
  refine .abs ∅ _ (fun x _ => ?_)
  simpa [cons, h, t] using LC.app (LC.app (.fvar x) h) t

private theorem bindings_lc (xs : List Nat) {env : CSLibTerm} (h : LC env) :
    LC (bindings xs env) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact cons_lc (.fvar x) ih

private theorem contract {body arg target : CSLibTerm} (hb : LC body.abs) (ha : LC arg)
    (h : open' body arg = target) : body.abs.app arg ⟶β* target :=
  h ▸ ReflTransGen.single (.base (.beta hb ha))

private theorem cons_true {head tail : CSLibTerm} (h : LC head) (t : LC tail) :
    (cons head tail).app tt ⟶β* head := by
  have first : (cons head tail).app tt ⟶β* (tt.app head).app tail :=
    contract (cons_lc h t) tt_lc (by simp [h, t])
  have second : tt.app head ⟶β* head.abs := contract tt_lc h (by simp)
  have absHead : LC head.abs := .abs ∅ _ (fun _ _ => by rwa [open', open_closed h])
  exact first.trans ((FullBeta.redex_app_l_cong second t).trans (contract absHead t (by simp [h])))

private theorem cons_false {head tail : CSLibTerm} (h : LC head) (t : LC tail) :
    (cons head tail).app ff ⟶β* tail := by
  have first : (cons head tail).app ff ⟶β* (ff.app head).app tail :=
    contract (cons_lc h t) ff_lc (by simp [h, t])
  have second : ff.app head ⟶β* toCSLib identity := contract ff_lc h (by rfl)
  have third : (toCSLib identity).app tail ⟶β* tail :=
    contract ((closed_iff_lc _).mp identity_code.2.2) t (by rfl)
  exact first.trans ((FullBeta.redex_app_l_cong second t).trans third)

private theorem select_cong (n : Nat) {first second : CSLibTerm} (h : first ⟶β* second) :
    select n first ⟶β* select n second := by
  induction n generalizing first second with
  | zero => exact FullBeta.redex_app_l_cong h tt_lc
  | succ n ih => exact ih (FullBeta.redex_app_l_cong h ff_lc)

private theorem tupleFold_lc (entries : List Term) {tail : Term}
    (he : ∀ entry ∈ entries, Closed entry) (ht : Closed tail) :
    LC (toCSLib (entries.foldr tupleBody tail)) := by
  induction entries with
  | nil => exact (closed_iff_lc _).mp ht
  | cons entry entries ih =>
    exact cons_lc ((closed_iff_lc _).mp (he entry (by simp)))
      (ih (fun t hm => he t (List.mem_cons_of_mem _ hm)))

public theorem selectBinding_foldr {entries : List Term} {n : Nat} {entry tail : Term}
    (h : entries[n]? = some entry) (he : ∀ value ∈ entries, Closed value) (ht : Closed tail) :
    BetaSteps (selectBinding n (entries.foldr tupleBody tail)) entry := by
  apply betaSteps_iff.mpr
  rw [toCSLib_selectBinding]
  induction entries generalizing n with
  | nil => simp at h
  | cons head rest ih =>
    have hl := (closed_iff_lc _).mp (he head (by simp))
    have hr (value : Term) (hv : value ∈ rest) := he value (List.mem_cons_of_mem _ hv)
    have tailLc := tupleFold_lc rest hr ht
    cases n with
    | zero =>
      cases Option.some.inj h
      exact cons_true hl tailLc
    | succ n => exact (select_cong n (cons_false hl tailLc)).trans (ih h hr)

private def lookup : Nat → List Nat → CSLibTerm → CSLibTerm
  | n, [], env => select n env
  | 0, x :: _, _ => .fvar x
  | n + 1, _ :: xs, env => lookup n xs env

private theorem lookup_lc (n : Nat) (xs : List Nat) {env : CSLibTerm} (h : LC env) :
    LC (lookup n xs env) := by
  induction xs generalizing n with
  | nil => cases n <;> exact select_lc _ h
  | cons x xs ih => cases n with
    | zero => exact .fvar x
    | succ n => exact ih n

private theorem index_steps (n : Nat) (xs : List Nat) {env : CSLibTerm} (h : LC env) :
    (toCSLib (indexClosure n)).app (bindings xs env) ⟶β* lookup n xs env := by
  induction n generalizing xs env with
  | zero =>
    have lc := bindings_lc xs h
    have step : (toCSLib (indexClosure 0)).app (bindings xs env) ⟶β* (bindings xs env).app tt :=
      contract (closure_lc (Term.var 0)) lc (by simp)
    cases xs with
    | nil => exact step
    | cons x xs => exact step.trans (cons_true (.fvar x) (bindings_lc xs h))
  | succ n ih =>
    have lc := bindings_lc xs h
    have step : (toCSLib (indexClosure (n + 1))).app (bindings xs env) ⟶β*
        (toCSLib (indexClosure n)).app ((bindings xs env).app ff) := by
      apply contract (closure_lc (Term.var (n + 1))) lc
      have cn := closure_lc (Term.var n)
      change LC (toCSLib (indexClosure n)) at cn
      simp [cn]
    cases xs with
    | nil =>
      apply step.trans
      have next := ih [] (.app h ff_lc)
      cases n <;> exact next
    | cons x xs => exact step.trans ((FullBeta.redex_app_r_cong
        (cons_false (.fvar x) (bindings_lc xs h)) (closure_lc (Term.var n))).trans (ih xs h))

-- `depth` source variables remain bound. `xs` supplies the enclosing source
-- binders opened by the proof, with the paper's environment beyond those names.
private def reify (depth : Nat) (xs : List Nat) (env : CSLibTerm) : Term → CSLibTerm
  | .var n => if n < depth then .bvar n else lookup (n - depth) xs env
  | .lam body => .abs (reify (depth + 1) xs env body)
  | .app fn arg => .app (reify depth xs env fn) (reify depth xs env arg)

private theorem open_reify (term : Term) (k : Nat) (xs : List Nat) (x : Nat)
    {env : CSLibTerm} (h : LC env) :
    openRec k (.fvar x) (reify (k + 1) xs env term) = reify k (x :: xs) env term := by
  induction term generalizing k with
  | var n =>
    simp only [reify]
    by_cases smaller : n < k
    · have hnk : ¬ k = n := by omega
      simp [smaller, show n < k + 1 by omega, hnk]
    · by_cases eq : n = k
      · subst n
        simp [lookup]
      · have larger : ¬ n < k + 1 := by omega
        have sub : n - k = (n - (k + 1)) + 1 := by omega
        simp [smaller, larger, sub, lookup, lookup_lc _ _ h]
  | lam body ih => simp [reify, ih]
  | app fn arg ihFn ihArg => simp [reify, ihFn, ihArg]

private theorem open_environment (term : Term) (depth : Nat) (env : CSLibTerm) :
    openRec depth env (toCSLib (withEnvironment depth term)) = reify depth [] env term := by
  induction term generalizing depth with
  | var n =>
    by_cases smaller : n < depth
    · simp [withEnvironment, reify, smaller, show ¬ depth = n by omega]
    · simp [withEnvironment, reify, smaller, toCSLib_selectBinding, lookup, open_select]
  | lam body ih => simp [withEnvironment, reify, ih]
  | app fn arg ihFn ihArg => simp [withEnvironment, reify, ihFn, ihArg]

private theorem environment_steps (term : Term) (xs : List Nat) {env : CSLibTerm} (h : LC env) :
    (toCSLib (parserClosure term)).app (bindings xs env) ⟶β* reify 0 xs env term := by
  induction term generalizing xs env with
  | var n => simpa [parserClosure, reify] using index_steps n xs h
  | lam body ih =>
    have lc := bindings_lc xs h
    have step : (toCSLib (parserClosure (ƛ body))).app (bindings xs env) ⟶β*
        ((toCSLib (parserClosure body)).app (cons (.bvar 1) (bindings xs env))).abs := by
      apply contract (closure_lc (ƛ body)) lc
      simp [tupleBody, cons]
    refine step.trans (FullBeta.redex_abs_cong ∅ (fun x _ => ?_))
    simpa [cons, lc, reify, open_reify body 0 xs x h, bindings] using ih (x :: xs) h
  | app fn arg ihFn ihArg =>
    have lc := bindings_lc xs h
    have step : (toCSLib (parserClosure (fn ⬝ arg))).app (bindings xs env) ⟶β*
        ((toCSLib (parserClosure fn)).app (bindings xs env)).app
          ((toCSLib (parserClosure arg)).app (bindings xs env)) := by
      apply contract (closure_lc (fn ⬝ arg)) lc
      simp
    have fnSteps := ihFn xs h
    have argSteps := ihArg xs h
    have argLc := LC.app (closure_lc arg) lc
    have fnLc : LC (reify 0 xs env fn) := by
      rcases FullBeta.steps_lc_or_rfl fnSteps with hSteps | eq
      · exact hSteps.2
      · rw [← eq]
        exact LC.app (closure_lc fn) lc
    exact step.trans ((FullBeta.redex_app_l_cong fnSteps argLc).trans
      (FullBeta.redex_app_r_cong argSteps fnLc))

private theorem abstract_steps (term : Term) : BetaSteps (parserClosure term) (abstractEnvironment term) := by
  have steps : toCSLib (parserClosure term) ⟶β* toCSLib (abstractEnvironment term) := by
    cases term with
    | var n =>
      cases n with
      | zero => rfl
      | succ n =>
        refine FullBeta.redex_abs_cong ∅ (fun x _ => ?_)
        simp only [open', open_environment]
        have hn := closure_lc (Term.var n)
        change LC (toCSLib (indexClosure n)) at hn
        simpa [indexClosure, reify, lookup, select, hn, bindings] using
          (index_steps n [] (.app (.fvar x) ff_lc))
    | lam body =>
      refine FullBeta.redex_abs_cong ∅ (fun x _ => ?_)
      simp only [open', open_environment]
      have xLc : LC (.fvar x : CSLibTerm) := .fvar x
      refine FullBeta.redex_abs_cong ∅ (fun y _ => ?_)
      simpa [tupleBody, cons, reify, open_reify body 0 [] y xLc, bindings] using
        environment_steps body [y] xLc
    | app fn arg =>
      refine FullBeta.redex_abs_cong ∅ (fun x _ => ?_)
      simp only [open', open_environment]
      have xLc : LC (.fvar x : CSLibTerm) := .fvar x
      have f := environment_steps fn [] xLc
      have a := environment_steps arg [] xLc
      have fLc : LC (reify 0 [] (.fvar x) fn) := by
        rcases FullBeta.steps_lc_or_rfl f with hSteps | eq
        · exact hSteps.2
        · rw [← eq]
          exact .app (closure_lc fn) xLc
      simpa [reify, bindings] using
        (FullBeta.redex_app_l_cong f (.app (closure_lc arg) xLc) |>.trans
          (FullBeta.redex_app_r_cong a fLc))
  exact betaSteps_iff.mpr steps

public theorem withEnvironment_eq_of_scoped (term : Term) (depth : Nat) (h : WellScoped depth term) :
    withEnvironment depth term = term := by
  induction term generalizing depth with
  | var n =>
    change n < depth at h
    simp [withEnvironment, h]
  | lam body ih => exact congrArg Term.lam (ih (depth + 1) h)
  | app fn arg ihFn ihArg => exact congrArg₂ Term.app (ihFn depth h.1) (ihArg depth h.2)

public theorem encode_reduces_environment (term : Term) {continuation tail : Term}
    (hc : Closed continuation) (ht : Closed tail) :
    BetaSteps (interpret continuation (encode term) tail)
      (continuation ⬝ abstractEnvironment term ⬝ tail) := by
  apply (encode_reduces term hc ht).trans
  exact betaSteps_iff.mpr (FullBeta.redex_app_l_cong (FullBeta.redex_app_r_cong
    (betaSteps_iff.mp (abstract_steps term)) ((closed_iff_lc _).mp hc)) ((closed_iff_lc _).mp ht))

public theorem parsePrefix_reduces {bits suffix : List Bool} {term continuation tail : Term}
    (h : parsePrefix bits = some (term, suffix)) (hc : Closed continuation) (ht : Closed tail) :
    BetaSteps (interpret continuation bits tail)
      (.app (.app continuation (abstractEnvironment term)) (streamPrefix suffix tail)) := by
  rw [parsePrefix_eq_some_iff.mp h, interpret, streamPrefix_append]
  exact encode_reduces_environment term hc (streamPrefix_closed suffix ht)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Proofs

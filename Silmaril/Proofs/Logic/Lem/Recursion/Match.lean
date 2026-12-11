module

public import Silmaril.Logic.Lem.Recursion.Source.Match.Defs

/-! # List substitution and agreement with ordered pattern matching -/

public section

namespace Silmaril.Logic.Lem.Recursion.Source.Proofs

open Core Directives

variable {ps : List String} {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Binding}
  {h : Header w s bs ps} {src : Binding} {a b : Ty ps.length}

open Cases

section

variable (c : Cases h src a b) {I : TypeModel} (M : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv ps.length)

private theorem nil_env (N : Model w.frag) (hl : N.reduct w.lists = Lists.model) :
    (fun i => (nilSub w a i).eval N δ (emptyEnv δ)) = Env.push (a := .list a) (emptyEnv δ) [] := by
  funext i
  refine Fin.cases ?_ (fun j => j.elim0) i
  change ((Lists.nil a).map w.lists).eval N δ (emptyEnv δ) = []
  rw [Term.eval_map, hl, Lists.eval_nil]

private theorem cons_env (N : Model w.frag) (hl : N.reduct w.lists = Lists.model)
    (x : Val δ a) (xs : List (Val δ a)) :
    (fun i => (consSub w a i).eval N δ (((emptyEnv δ).push x).push xs)) =
      Env.push (a := .list a) (((emptyEnv δ).push (a := .list a) (x :: xs)).push x) xs := by
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases ?_ (fun v => v.elim0) k) j) i
  let ρ : Env δ ((one a).push (.list a)) := ((emptyEnv δ).push x).push xs
  change ((Lists.cons a).map w.lists).eval N δ ρ x xs = x :: xs
  rw [Term.eval_map, hl, Lists.eval_cons]

theorem run_value (st : (M.reduct Hom.left).reduct w.data = Data.model)
    (li : (M.reduct Hom.left).reduct w.lists = Lists.model) (xs : List (Val δ a)) :
    (c.rules.select δ xs).body.run (M.reduct Hom.left) (h.sig.table (M.reduct Hom.right) δ)
      (c.rules.select δ xs).env = c.value M δ xs := by
  cases xs with
  | nil =>
    dsimp only [rules, Rules.select, Clause.nil, value]
    rw [Body.run_subst, nil_env δ _ li]
    exact (c.nil.demand.eval M st δ _).symm
  | cons x xs =>
    dsimp only [rules, Rules.select, Clause.cons, value]
    rw [Body.run_subst, cons_env δ _ li]
    exact (c.cons.demand.eval M st δ _).symm

open Silmaril.Logic.Lem.Pattern (Pat Includes Observations)

variable [Observations] (st : (M.reduct Hom.left).reduct w.data = Data.model)

private theorem first_aux (ρ : Env δ (one (.list a))) (xs : List (Val δ a)) :
    Lem.Pattern.First (l := [(c.param, .list a)]) (a := .list a) δ ρ xs (c.matrix M st) (c.index δ xs) (match xs with
      | [] => c.nil.rhs.term.eval M δ ρ
      | x :: ys => c.cons.rhs.term.eval M δ ((ρ.push x).push (a := .list a) ys)) := by
  cases xs with
  | nil =>
    dsimp only [matrix, Cases.index]
    rw [← show (c.nil.rhs.term.map Hom.left).eval (M.sum Lem.Pattern.Primitives.model) δ ρ =
      c.nil.rhs.term.eval M δ ρ from Term.eval_map ..]
    cases c.consFirst with
    | false => exact .hit ⟨[], ⟨rfl, rfl⟩, rfl⟩
    | true =>
      apply Lem.Pattern.First.skip
      · rintro ⟨σ, h⟩
        obtain ⟨_, _, bad, _⟩ := (Pat.matches_cons ..).mp h
        cases bad
      · exact .hit ⟨[], ⟨rfl, rfl⟩, rfl⟩
  | cons x xs =>
    dsimp only [matrix, Cases.index]
    let σ := (ρ.push x).push (a := .list a) xs
    rw [← show (c.cons.rhs.term.map Hom.left).eval (M.sum Lem.Pattern.Primitives.model) δ σ =
      c.cons.rhs.term.eval M δ σ from Term.eval_map ..]
    cases c.consFirst
    · apply Lem.Pattern.First.skip (by rintro ⟨_, _, ⟨bad, _⟩, _⟩; cases bad)
      exact .hit ((Pat.matches_cons ..).mpr ⟨x, xs, rfl, ρ.push x, rfl, rfl⟩)
    · exact .hit ((Pat.matches_cons ..).mpr ⟨x, xs, rfl, ρ.push x, rfl, rfl⟩)

theorem covers : Lem.Pattern.Covers (c.matrix M st) := by
  intro δ ρ xs
  exact ⟨_, _, first_aux c M δ st ρ xs⟩

theorem first_index (xs : List (Val δ a)) :
    Lem.Pattern.First (l := [(c.param, .list a)]) (a := .list a) δ ((emptyEnv δ).push (a := .list a) xs)
      xs (c.matrix M st) (c.index δ xs) (c.value M δ xs) := by
  cases xs <;> exact first_aux c M δ st _ _

end

private theorem cast_run {I : TypeModel} (M : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv ps.length)
    (st : (M.reduct Hom.left).reduct w.data = Data.model)
    (li : (M.reduct Hom.left).reduct w.lists = Lists.model)
    (c : Cases h src a b) {d : Ty ps.length} (e : .list a = d) (xs : List (Val δ a)) :
    let rs : Rules w.frag h.sig d b := e ▸ c.rules
    let row := rs.select δ (Cases.input e δ xs)
    row.body.run (M.reduct Hom.left) (h.sig.table (M.reduct Hom.right) δ) row.env = c.value M δ xs := by
  cases e
  exact run_value c M δ st li xs

theorem cases_equation {I : TypeModel} {g : Group w.frag h.sig}
    {M : Model (w.frag.sum h.sig.fragment)} {i : Fin h.names.length}
    (c : Cases h src a (h.sig.cod i)) {e : .list a = h.sig.dom i}
    (st : (M.reduct Hom.left).reduct w.data = Data.model)
    (li : (M.reduct Hom.left).reduct w.lists = Lists.model) (hv : g.Valid M)
    (hc : g.rules i = e ▸ c.rules) (δ : TyEnv ps.length) (xs : List (Val δ a)) :
    M _ (.inr (.fn i)) δ (Cases.input e δ xs) = c.value M δ xs := by
  have eq := congrFun ((g.valid_iff M).mp hv δ) ⟨i, Cases.input e δ xs⟩
  dsimp only [Group.step, Group.frame] at eq
  rw [hc] at eq
  exact eq.symm.trans (cast_run M δ st li c e xs)

end Silmaril.Logic.Lem.Recursion.Source.Proofs

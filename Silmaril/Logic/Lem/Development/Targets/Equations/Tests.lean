module

import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Lean.Util.CollectAxioms

/-! # An imported polymorphic definition and a missing equation -/

namespace Silmaril.Logic.Lem.Development.Target.Tests
open Core
open scoped Shallow

private def files := lem_files% [
  "b.lem" => "import A
let accept x = A.keep x
lemma every : forall y. accept y
assert ground : accept true",
  "a.lem" => "let keep x = true"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def linked (isa : Bool) := files.standard (target isa) (by cases isa <;> decide +kernel)

private theorem accepted (isa : Bool) : Standard.linkSources (target isa) _ = .ok (linked isa) :=
  files.standard_ok _

private abbrev b (isa : Bool) := (linked isa).development

-- Inspect the emitted syntax as well as checking its interpretation below.
private def shapeHOL {F} (q : Lem.ToHOL.family.Assertion F) : Bool :=
  (q.sentence.hyps.card == 0) && match q.sentence.concl with
    | .app (.app (.const (.eq _)) _) _ => true
    | _ => false

private def shapeHOL4 {F} (q : HOL4.FromLem.Family.family.Assertion F) : Bool :=
  match q.sentence with
  | .eq .. => true
  | _ => false

private def shapePure {F} (q : ToIsabelle.Judgment F) : Bool :=
  match q.formula with
  | .all .. => true
  | _ => false

#guard (compileHOL (b false)).equations.map (shapeHOL ∘ Prod.snd) == [true, true]
#guard (compileHOL4 (b false)).equations.map (shapeHOL4 ∘ Prod.snd) == [true, true]
#guard (compileHOL4 (b false)).goals.map (shapeHOL4 ∘ Prod.snd) == [true, false]
#guard (compileIsabelle (b true)).goals.map (shapePure ∘ Prod.snd) == [true, false]

open HOL4.FromLem in
private def indexed (path : List String) (size : Nat) : Nominal :=
  ⟨⟨path, "vec", 1, 1⟩, fun _ => size⟩

open HOL4.FromLem.Family.Generated in
#guard ops (key (indexed ["", "α"] 123)) == some 1 &&
  key (indexed ["", "α"] 123) != key (indexed ["α"] 123) &&
  key (indexed ["α"] 123) != key (indexed ["α"] 124)

private def every (isa : Bool) := Shallow.namedObligation (b isa) ["B", "every"] (by cases isa <;> decide +kernel)
private def ground (isa : Bool) := Shallow.namedObligation (b isa) ["B", "ground"] (by cases isa <;> decide +kernel)

private theorem all_goals (isa : Bool) : (b isa).obligations = [(every isa).claim, (ground isa).claim] := by
  cases isa <;> lem_rfl

private theorem params (isa : Bool) :
    ((every isa).claim.sentence.params, (every isa).claim.sentence.depth) = (1,1) := by
  cases isa <;> lem_rfl

private theorem yes (isa : Bool) (q : Elaboration.Obligation (b isa).world) (hq : q ∈ (b isa).obligations) :
    q.body.sentence.holds (runtime q.origin) := by
  rw [all_goals, List.mem_cons, List.mem_singleton] at hq
  rcases hq with rfl | rfl <;> intro δ ρ <;> cases isa <;> lem_rfl

open Silmaril.Inst (Comorphism)
open Standard.VerifiedTargets (includeImports)
universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Comorphism Core.institution B}
  (E : EquationCompiler c)

private theorem order (isa : Bool) :
    (E.equations (b isa).files.extension).map Prod.fst = [["A","keep"],["B","accept"]] := by
  cases isa <;> lem_rfl

private abbrev poly : Scheme := ⟨1, .arr (.param 0) .bool⟩
private abbrev root (isa : Bool) := Elaboration.World.start (linked isa).prepared.rules (linked isa).prepared.types
private abbrev env (isa : Bool) :=
  ((root isa).frag.sum (Elaboration.single poly)).sum (Elaboration.single poly)

private theorem shape (isa : Bool) : (b isa).world.frag = env isa := by cases isa <;> lem_rfl

private noncomputable def table {T : TypeModel} (ok : Bool) : @Core.Model T (Elaboration.single poly) := by
  classical
  exact fun | _, .fresh, δ => fun _ => ok || decide (¬ Subsingleton (δ 0).carrier)

private noncomputable def bad (isa : Bool) : Interpretation (b isa).world.frag :=
  (shape isa).symm ▸ join (join (runtime (root isa)) (table true)) (table false)

private theorem bad_inputs (isa : Bool) :
    (bad isa).reduct (includeImports (b isa).files.extension) =
      (runtime (b isa).world).reduct (includeImports (b isa).files.extension) := by
  cases isa <;> lem_rfl

private def keep (isa : Bool) : (b isa).world.frag.Const poly :=
  (shape isa).symm ▸ (Sum.inl (.inr .fresh) : (env isa).Const poly)

private abbrev rhs (isa : Bool) : Elaboration.Body (b isa).world.frag poly := .lam (.bool true)

private theorem kept (isa : Bool) :
    (E.equations (b isa).files.extension).dropLast =
      [(["A","keep"], E.emit (Indreln.Binders.global (keep isa)) (rhs isa))] := by
  cases isa <;> lem_rfl

private theorem first_ok (isa : Bool) : Lem.ToHOL.family.holds (bad isa)
    (Lem.ToHOL.equation (Indreln.Binders.global (keep isa)) (rhs isa)) := by
  apply (body_equation_iff _ _ _).mpr
  intro δ
  cases isa <;> lem_rfl

private theorem ground_ok (isa : Bool) : (ground isa).claim.sentence.holds (bad isa) := by
  classical
  intro δ ρ
  cases isa <;> lem_show (decide (¬ Subsingleton Bool) = true) <;>
    exact decide_eq_true (fun h => Bool.false_ne_true (h.elim false true))

private theorem schema_fails (isa : Bool) : ¬ (every isa).claim.sentence.holds (bad isa) := by
  classical
  let δ : TyEnv (every isa).claim.sentence.params := fun _ => ⟨Unit, ()⟩
  let _ := (bad isa).types
  let ρ : Env δ (every isa).claim.sentence.ctx := fun i => (Ty.denote δ _).point
  have eq : (every isa).claim.sentence.body.eval (bad isa).terms δ ρ =
      decide (¬ Subsingleton Unit) := by cases isa <;> lem_rfl
  exact fun h => (of_decide_eq_true (eq.symm.trans (h δ ρ))) inferInstance

private def Result (isa : Bool) : Prop :=
  let e := (b isa).files.extension
  let F := (b isa).world.frag
  let sat := (B.I.obj (c.sig F)).Sat
  let inputs := fun X => (c.mod F X).reduct (includeImports e) = (runtime (b isa).world).reduct (includeImports e)
  (∃ X, E.Solves e X ∧ inputs X ∧ ∀ row ∈ goals c (b isa), sat X row.2) ∧
  ∃ X, inputs X ∧ (∀ row ∈ (E.equations e).dropLast, sat X row.2) ∧
    sat X (c.sen F (ground isa).claim.sentence) ∧ ¬ sat X (c.sen F (every isa).claim.sentence) ∧ ¬ E.Solves e X

private theorem result (cover : c.ModelExpansive) (isa : Bool) : Result E isa := by
  refine ⟨(E.runtime_goals_iff _ cover).mp (yes isa), ?_⟩
  obtain ⟨X, h⟩ := cover _ (bad isa)
  change c.mod _ X = bad isa at h
  have hi := (congrArg (Interpretation.reduct (includeImports (b isa).files.extension)) h).trans (bad_inputs isa)
  have compare (p : Sentence (b isa).world.frag) :
      (B.I.obj _).Sat X (c.sen _ p) ↔ p.holds (bad isa) :=
    ((c.ρ.app _).sat X p).trans (iff_of_eq (congrArg p.holds h))
  refine ⟨X, hi, ?_, (compare _).mpr (ground_ok isa), fun hp => schema_fails isa ((compare _).mp hp), ?_⟩
  · rw [kept, List.forall_mem_singleton]
    exact (E.sat _ _ _).mpr (h.symm ▸ first_ok isa)
  · intro hs
    have eq := h.symm.trans ((E.runtime_iff _ X).mpr ⟨hs, hi⟩)
    have hy := yes isa _ (List.mem_of_find?_eq_some (every isa).found)
    exact schema_fails isa (eq.symm ▸ (obligation_origin _).mpr hy)

private theorem internal (isa : Bool) : Result hol isa :=
  result hol Lem.ToHOL.lower_modelExpansive isa

private theorem qualified (V : HOL4.FromLem.Family.Supply) : Result (hol4 V) false :=
  result (hol4 V) (HOL4.FromLem.Family.lower_modelExpansive V) false

private theorem pure : Result isabelle true :=
  result isabelle ToIsabelle.modelExpansive true

private theorem sorted (V : HOL4.FromLem.Family.Supply) : Result ((hol4 V).post HOL4.FromLem.Family.toSorted) false :=
  result _ (HOL4.FromLem.Family.composed_modelExpansive V) false

private theorem viaHOL : Result (hol.post ToIsabelle.fromHOL) true :=
  result _ ToIsabelle.viaHOL_expansive true

run_elab do
  for thm in [``accepted, ``order, ``params, ``internal, ``qualified, ``pure, ``sorted, ``viaHOL,
      ``HOL4.FromLem.Basic.comparison_iff, ``HOL4.FromLem.Family.Generated.injective,
      ``HOL4.FromLem.Family.Generated.arity, ``HOL4.FromLem.Family.Generated.separated,
      ``compileHOL_correct, ``compileHOL4_correct, ``compileIsabelle_correct, ``holds_shallow_iff,
      ``permitted_iff, ``EquationCompiler.cover_inputs_iff, ``EquationCompiler.runtime_goals_at,
      ``compileHOL_eq, ``compileHOL4_eq, ``compileIsabelle_eq, ``goals_jobs, ``goal_iff,
      ``EquationCompiler.residual_equation_iff, ``EquationCompiler.definition_mem, ``EquationCompiler.solves_append,
      ``EquationCompiler.admitted_iff, ``EquationCompiler.solves_iff, ``EquationCompiler.reduct_iff,
      ``EquationCompiler.no_install_iff, ``EquationCompiler.pins_iff, ``EquationCompiler.expands_iff,
      ``EquationCompiler.entails_iff, ``EquationCompiler.runtime_iff, ``EquationCompiler.runtime_exists,
      ``EquationCompiler.runtime_goals_iff] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Development.Target.Tests

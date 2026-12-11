module

import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import Silmaril.Logic.Lem.Development.Targets.Equations.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Silmaril.Logic.Lem.Development.Targets.Equations.Instances

/-! # All equations and claims can hold at nonstandard primitive inputs -/

namespace Silmaril.Logic.Lem.Development.Target.SourceTests
open Core
open scoped Shallow

private def files := lem_files% [
  "b.lem" => "import A
let choose x = if false then true else false
lemma every : forall y. choose y",
  "a.lem" => "assert branch : if false then true else false"]

private abbrev b := (lem_basic% files .hol).development
private abbrev first := (Shallow.namedObligation b ["A", "branch"] (by decide +kernel)).claim
private abbrev second := (Shallow.namedObligation b ["B", "every"] (by decide +kernel)).claim

#guard (compileHOL4 b).goals.map (fun r => r.2.params) == [0,1]

local instance : TypeModel := .unit

-- The sole changed import ignores the test and always takes the first branch.
private def data : Core.Model Data.fragment
  | _, .cond, _ => fun _ x _ => x
  | s, op, δ => Data.model s op δ

private def input : Interpretation Elaboration.World.initial.frag := ⟨.unit, data.sum Lists.model⟩
open Standard.VerifiedTargets (restore Imports restore_free restore_reduct)
private def inputs : Interpretation (Imports b.files.extension) :=
  (show Elaboration.World.initial.frag = Imports b.files.extension by lem_rfl) ▸ input
private def bad := restore b.files.extension inputs
private theorem restored :
    restore b.files.extension (bad.reduct (Standard.VerifiedTargets.includeImports b.files.extension)) = bad :=
  restore_reduct _ (restore_free _ inputs).1

private theorem wrong : first.sentence.holds bad ∧ second.sentence.holds bad := by
  constructor <;> intro δ ρ <;> lem_rfl

open Reconstruction.Expression
open Silmaril.Inst (Comorphism)

private def read (q : Elaboration.Obligation b.world) :=
  Read.read q.origin q.scope (ps := q.body.params) noForms (fun _ _ => True)
    (fun _ => Read.decline _ _ _ _) (Read.depth q.body.matrix)
    q.body.locals q.body.ctx q.body.matrix q.body.checked.term

private def branch := (read first).get (by lem_rfl)
private def every := (read second).get (by lem_rfl)

-- The original conditional does not inspect any globals. Its value is
-- false even in the preceding interpretation used by the bad model.
private theorem original (M : Interpretation b.world.frag) :
    letI := M.types
    ∀ δ ρ, branch.tree.denote (M.terms.reduct first.extension.hom) δ noForms ρ = false := by
  intro δ ρ
  lem_rfl

universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}

example (N : B.Mod (c.sig b.world.frag))
    (std : ((c.mod _ N).reduct (Compilation.basis b.world)).terms = @Recursion.builtinModel (c.mod _ N).types) :
    letI := (c.mod _ N).types
    (B.I.obj _).Sat N (c.sen _ second.sentence) ↔
      ∀ δ ρ, every.tree.denote ((c.mod _ N).terms.reduct second.extension.hom) δ noForms ρ = true :=
  goal_source_iff second every N std (fun _ => noForms) (by intro δ q n qs op; cases op)

private theorem standard_fails (N : B.Mod (c.sig b.world.frag))
    (std : ((c.mod _ N).reduct (Compilation.basis b.world)).terms = @Recursion.builtinModel (c.mod _ N).types) :
    ¬ (B.I.obj _).Sat N (c.sen _ first.sentence) := by
  intro h
  let M := c.mod _ N
  let _ := M.types
  have atSource := (goal_source_iff first branch N std (fun _ => noForms) (by intro δ q n qs op; cases op)).mp h
  let δ : TyEnv first.body.params.length := fun _ => ⟨Unit, ()⟩
  let ρ : Env δ first.body.ctx := fun i => (Ty.denote δ _).point
  exact Bool.false_ne_true ((original M δ ρ).symm.trans (atSource δ ρ))

private def Failure (E : EquationCompiler c) : Prop :=
  ∃ N : B.Mod (c.sig b.world.frag), E.Solves b.files.extension N ∧
    (∀ r ∈ goals c b, (B.I.obj _).Sat N r.2) ∧
    ((c.mod _ N).reduct (Compilation.basis b.world)).terms ≠ @Recursion.builtinModel (c.mod _ N).types

private theorem failure (E : EquationCompiler c) (cover : c.ModelExpansive) : Failure E := by
  obtain ⟨N, eq⟩ := cover _ bad
  change c.mod _ N = bad at eq
  have sat (q : Elaboration.Obligation b.world) (h : q.sentence.holds bad) :
      (B.I.obj _).Sat N (c.sen _ q.sentence) :=
    ((c.ρ.app _).sat N _).mpr ((congrArg q.sentence.holds eq).mpr h)
  refine ⟨N, (E.solves_iff _ N).mpr (eq.symm ▸ restored), ?_, fun std => standard_fails N std (sat first wrong.1)⟩
  have rows : b.obligations = [first, second] := by lem_rfl
  rw [goals, rows]
  exact List.forall_mem_cons.mpr ⟨sat first wrong.1, List.forall_mem_singleton.mpr (sat second wrong.2)⟩

example : Failure hol := failure hol Lem.ToHOL.lower_modelExpansive
example (V : HOL4.FromLem.Family.Supply) : Failure (hol4 V) := failure _ (HOL4.FromLem.Family.lower_modelExpansive V)
example : Failure isabelle := failure _ ToIsabelle.modelExpansive

end Silmaril.Logic.Lem.Development.Target.SourceTests

module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Goals
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # An open Lem theorem and a false assertion both have source trees -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.GoalTests
open Core Elaboration
open scoped Shallow

private def files := lem_files% [
  "client.lem" => "import Choice
    theorem prefer : forall p x y. if p x then p (Choice.pick (p x) x y) else true
    assert wrong : Choice.pick false true false
    let later (x : 'a) = x",
  "choice.lem" => "val pick : forall 'a. bool -> 'a -> 'a -> 'a
    let inline pick b x y = if b then x else y"]

private def link (isa : Bool) :=
  files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private def later (isa : Bool) : Option (List String) :=
  let d := link isa
  d.development.files.jobs.attach.findSome? fun
    | ⟨.definition ["Client", "later"] _ none _, mem⟩ => (job? d mem 16).map (·.1.params)
    | _ => none

example (isa : Bool) : later isa = some ["a"] := by cases isa <;> lem_rfl

private def original (isa : Bool) (good : Bool) :=
  Shallow.namedObligation (link isa).development ["Client", if good then "prefer" else "wrong"]
    (by cases good <;> cases isa <;> lem_rfl)

private def tree (isa good : Bool) : Goal (link isa) (original isa good).claim :=
  (goal? (link isa) (original isa good).claim 16).get (by cases good <;> cases isa <;> lem_rfl)

example (isa : Bool) : (original isa true).claim.body.params.length = 1 ∧
    (original isa true).claim.body.locals = ["p", "x", "y"] := by
  cases isa <;> constructor <;> lem_rfl

example : (goal? (link false) (original false true).claim 1).isSome = false := by lem_rfl

private theorem prefer (δ : TyEnv 1) (p : (δ 0).carrier → Bool) (x y : (δ 0).carrier) :
    (if p x then p (if p x then x else y) else true) = true := by
  cases h : p x <;> simp [h]

private theorem accepted (isa : Bool) : ∀ δ ρ, Goal.value (tree isa true) δ ρ = true := by
  apply (Goal.holds_iff (tree isa true)).mp
  change (original isa true).Holds
  cases isa <;> lem_apply_curried prefer

private theorem wrong (isa : Bool) : Shallow.curriedOrigin (original isa false).claim =
    (∀ _ : TyEnv 0, false = true) := by cases isa <;> lem_rfl

private theorem rejected (isa : Bool) : ¬ ∀ δ ρ, Goal.value (tree isa false) δ ρ = true := by
  intro h
  have hh := (Development.obligation_origin _).mp ((Goal.holds_iff (tree isa false)).mpr h)
  exact Bool.noConfusion (((wrong isa).mp ((Shallow.curriedOrigin_eq _).mpr hh)) Fin.elim0)

example (V : HOL4.FromLem.Family.Supply) :
    HOL4.FromLem.Family.family.holds (Development.runtime (link false).development.world)
      (HOL4.FromLem.Family.sentence V (original false true).claim.sentence) :=
  (Goal.hol4_iff (tree false true) V).mpr (accepted false)

example : ¬(ToIsabelle.translate (original true false).claim.sentence).holds
    (ToIsabelle.expand (Development.runtime (link true).development.world)) :=
  (not_congr (Goal.isabelle_iff (tree true false))).mpr (rejected true)

run_cmd do
  for n in [``job?, ``goal?, ``Goal.lowers, ``Goal.eval, ``Goal.holds_iff, ``Goal.target_iff,
      ``Goal.hol4_iff, ``Goal.isabelle_iff, ``tree, ``accepted, ``rejected] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.GoalTests

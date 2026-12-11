module

import all Silmaril.Logic.Lem.Shallow.Whole
import Silmaril.Logic.Lem.Recursion.HigherOrder.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
meta import Lean.Util.CollectAxioms

/-! # Uniform mutual calls through a polymorphic list import -/

namespace Silmaril.Logic.Lem.Recursion.Source.Written.UniformTests
open Core Reconstruction
open scoped Shallow

set_option maxRecDepth 7500

-- At any earlier interpretation the checked rank also justifies the
-- higher-order evaluator, independently of its default on unvisited inputs.
open Classical in
example {w s bs ps} (q : Accepted w s bs ps) {I : TypeModel} (M : Model w.frag)
    (δ : TyEnv ps.length) (pad : Table q.header.sig δ Id) :
    let order := measure (q.group.height (δ := δ))
    HigherOrder.run (q.group.step (m := Id) M) order.rel order.wf pad = q.eval M δ := by
  intro order
  rw [HigherOrder.run_group _ order.wf (q.group.ranked_decreases M δ q.checked) pad,
    q.group.evalWF_eq, q.eval_eq]

private def files := lem_files% [
  "client.lem" => "import Parity
lemma two : forall x y. Parity.f [x; y]
assert odd : Parity.g [[true]]",
  "parity.lem" => "val f : forall 'a. list 'a -> bool
val g : forall 'a. list 'a -> bool
let rec f l = match l with [] -> true | x :: xs -> g xs end
and g l = match l with [] -> false | x :: xs -> f xs end"]

private def linked := lem_standard% files .hol
private def other := lem_standard% files .isabelle

example : Lem.Standard.linkSources .hol _ = .ok linked := files.standard_ok _
example : Lem.Standard.linkSources .isabelle _ = .ok other := files.standard_ok _

attribute [local irreducible] linked other

private noncomputable def checked := lem_whole% linked
private noncomputable def checkedOther := lem_whole% other
private def goal := lem_goal% linked.development ["Client", "two"]
private def odd := lem_goal% linked.development ["Client", "odd"]

example : goal.claim.body.params.length = 1 := by lem_rfl
example : Whole.ChainTree.erase _ checked.tree.files = files.val.reverse :=
  (Whole.ChainTree.erase_eq _ checked.tree.files).trans (by lem_rfl)
private theorem allTypes : goal.Holds := by intro δ ρ; lem_rfl
private theorem singleton : odd.Holds := by intro δ ρ; lem_rfl
example : checked.SourceHolds goal := (checked.source_iff goal).mpr allTypes
example : Shallow.TargetsHold linked.development := by lem_targets [allTypes, singleton]

private def secondGoal := lem_goal% other.development ["Client", "two"]
private def secondOdd := lem_goal% other.development ["Client", "odd"]
private theorem twoIsa : secondGoal.Holds := by intro δ ρ; lem_rfl
private theorem oddIsa : secondOdd.Holds := by intro δ ρ; lem_rfl
example : checkedOther.SourceHolds secondGoal := (checkedOther.source_iff secondGoal).mpr twoIsa
example : Shallow.TargetsHold other.development := by lem_targets [twoIsa, oddIsa]

-- Two independent parameters and two clauses per member. Keep the
-- earlier polymorphic consumer in the ordinary scope.
private def clauses := "let keep x = x
val f : forall 'a 'b. list ('a * 'b) -> bool
val g : forall 'a 'b. list ('a * 'b) -> bool
let rec f [] = true
and g (x :: xs) = keep (f xs)
and f (x :: xs) = g xs
and g [] = false
assert yes : g [(true, ())]
assert no : f [((), true)]"

private def links (t : Surface.Target) (src : String) := Lem.Standard.linkSources t [("clauses.lem", src)]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  match links t clauses with
  | .error _ => false
  | .ok d => (Whole.reportLinked d).all (·.accepted) && d.development.claims.map (·.run) == [true, false]

-- Reordering the parameter names fails the header check. Swapping
-- only the product factors preserves the header names, the Boolean
-- result and the descent on xs, but changes the recursive instance.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  !(links t (clauses.replace "val g : forall 'a 'b." "val g : forall 'b 'a.")).isOk &&
  !(links t (clauses.replace "val g : forall 'a 'b. list ('a * 'b)" "val g : forall 'a 'b. list ('b * 'a)")).isOk

-- The shared parameter can occur in the result, a pattern annotation
-- and a result annotation. Compose the functions at odd positions.
private def steps := lem_files% ["steps.lem" => "let then_do f g x = g (f x)
val f : forall 'a. list ('a -> 'a) -> 'a -> 'a
val g : forall 'a. list ('a -> 'a) -> 'a -> 'a
let rec f ([] : list ('a -> 'a)) = fun x -> x
and f (x :: xs) = g xs
and g [] = fun x -> x
and g (x :: xs) : 'a -> 'a = then_do x (f xs)"]

private def funcs := lem_standard% steps .hol
private def funcsIsa := lem_standard% steps .isabelle
private def compose := lem_export% funcs.development ["Steps", "g"]
  ⟨1, .arr (.list (.arr (.param 0) (.param 0))) (.arr (.param 0) (.param 0))⟩

private theorem alternate (A : Type) (x : A) (p q r : A → A) :
    (lem_at% compose [⟨A, x⟩]) [p, q, r] x = r (p x) := by lem_rfl

#guard (Whole.reportLinked funcs).all (·.accepted) && (Whole.reportLinked funcsIsa).all (·.accepted)

private def cycle := lem_files% ["cycle.lem" => "val f : forall 'a. list 'a -> bool
val g : forall 'a. list 'a -> bool
let rec f l = g l and g l = f l"]

example : (Lem.Standard.linkFiles .hol cycle.val).isOk = false := by lem_rfl
example : (Lem.Standard.linkFiles .isabelle cycle.val).isOk = false := by lem_rfl

run_cmd do
  for n in [``allTypes, ``twoIsa, ``alternate, ``accepted, ``assignment_iff, ``targets_iff, ``mutual_job,
      ``Accepted.portable, ``Development.accepted_bijective] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Recursion.Source.Written.UniformTests

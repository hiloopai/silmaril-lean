module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Indreln.Source.Linear.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # A linear predicate and its least interpretation in two prover selections -/

namespace Silmaril.Logic.Lem.Indreln.Source.LinearTests
open Elaboration
open scoped Shallow

private def file := lem_files% ["paths.lem" => "
indreln [P : bool -> bool -> bool]
  seed : forall x. x ==> P false x
  and compose : forall x. P false x ==> P true x

assert seed : P false true
assert step : P true true
assert absent : P false false
assert wrong : P true false
"]

private def site? := file.val.head?.bind fun f => f.decls.head?.bind fun d => match d.val with
  | .relations _ rs rules => some (rs, rules)
  | _ => none

private def site := site?.get (by lem_rfl)

private theorem linear : Linear site.1 site.2 := of_decide_eq_true (by lem_rfl)

private theorem linked (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t file.val).toOption.isSome = true := by
  rcases h with rfl | rfl <;> lem_rfl

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (Standard.linkFiles t file.val).toOption.map (fun d => d.2.claims.map Claim.run) ==
    some [true, true, false, false]

-- Two children are legal positive recursion but need a derivation tree.
private def twice (r : Surface.Rule) : Surface.Rule :=
  { r with premise := ⟨r.premise.span, .binop r.premise ⟨r.premise.span, "&&"⟩ r.premise⟩ }

private theorem branching : ¬ Linear site.1 (site.2.map twice) := of_decide_eq_true (by lem_rfl)

run_elab do
  for name in [``linear, ``linked, ``branching, ``RuleLinks.callCount, ``Adapter.Interprets.linear_iff] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Indreln.Source.LinearTests

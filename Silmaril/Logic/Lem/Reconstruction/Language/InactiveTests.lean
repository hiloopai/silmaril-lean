module

import Silmaril.Logic.Lem.Reconstruction.Language.Inactive
import all Silmaril.Logic.Lem.Shallow.Notation
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Excluded declarations shadow imports without extending the store -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Inactive.Tests
open Elaboration
open scoped Shallow

private def input := lem_files% ["prior.lem" => "let x = true", "demo.lem" =>
"open import Prior
let {hol} (x,y) = (false,true)
indreln {hol} [p : bool -> bool witness type w; f : input -> list]
pos : forall x. true ==> p x"]

private abbrev prior := input.val[0]'(by decide)
private abbrev demo := input.val[1]'(by decide)
private abbrev imported := demo.decls[0]'(by decide)
private abbrev pair := demo.decls[1]'(by decide)
private abbrev group := demo.decls[2]'(by decide)
private abbrev sel : Selection := ⟨.isabelle, some {}⟩

private abbrev s := sel.scope [] prior "Prior"
private abbrev sig : Signature := ⟨[], .bool⟩
private abbrev g := ({} : Store).add [(s.key "x", sig.scheme)]
private abbrev x := prior.decls[0]'(by decide)
private abbrev binding := (match x.val with
  | .value (.plain _ b) => bindingRhs b
  | _ => none).get (by decide +kernel)
private abbrev first : Outline := ⟨"Prior", s.bindKey "x" none, [.definition (s.key "x") s.visible none binding.2]⟩

private theorem before : FileTyped sel [] {} prior first g := by
  refine ⟨⟨by lem_rfl, rfl, by decide +kernel⟩, ?_, ?_⟩
  · refine .step (d := x) (xs := first.jobs) (ys := []) ?_ (.done rfl rfl rfl)
    exact .value (s := s) (x := binding.1) (e := binding.2) (by lem_rfl) (by lem_rfl)
      (by decide +kernel) (by decide +kernel) none
  · apply Checks.cons (u := g) _ (.nil g)
    refine .definition (sig := sig) ?_ .bool
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, .inr (.inl rfl), rfl, rfl, .nil, fun _ h => nomatch h⟩

private abbrev reg := first.register []
private abbrev root := sel.scope reg demo "Demo"
private abbrev opened := root.useModules .openImport [first.finalScope.exports]
private abbrev mid := opened.skip pair.val ["y", "x"]
private abbrev names := ["p", "f", "pos_witness"]
private abbrev out := mid.skip group.val names
private abbrev last : Outline := ⟨"Demo", out, []⟩

private theorem opens : Action .isabelle root imported.val opened [] :=
  .modules (.cons (.child (by lem_rfl) (.here _)) .nil)

private theorem vars : reservations opened pair.val = some ["y", "x"] := by lem_rfl

private theorem generated : reservations mid group.val = some names := by lem_rfl

private theorem paired : Action .isabelle opened pair.val mid [] :=
  .inactive (by lem_rfl) vars (by lem_rfl)

private theorem grouped : Action .isabelle mid group.val out [] :=
  .inactive (by lem_rfl) generated (by lem_rfl)

private theorem after : FileTyped sel reg g demo last g :=
  ⟨⟨by lem_rfl, by lem_rfl, by decide +kernel⟩,
   .step opens (.step paired (.step grouped (.done (by lem_rfl) (by lem_rfl) (by lem_rfl)))), .nil g⟩

/-- Both original files typecheck from the empty store. The importing
file has no jobs. Its trace distinguishes the scopes of the two exclusions. -/
theorem checked : ChainTyped sel [] {} input.val (last.register reg) g :=
  .cons before (.cons after (.nil _ _))

theorem traced : Elaboration.Trace .isabelle root demo.decls out [] [(opened, pair), (mid, group)] :=
  .step opens (.step paired (.step grouped .done))

theorem shadows : opened.visible.values.lookup "x" = some ["Prior", "x"] ∧
    out.visible.values.lookup "x" = some ["Demo", "x"] ∧
    g.known ["Prior", "x"] sig.scheme ∧ g.values.lookup ["Demo", "x"] = none :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

example : out.exports.constructorAt ["pos_witness"] = some ["Demo", "pos_witness"] ∧
    out.exports.typeAt ["w"] = some ⟨["Demo"], "w", 0, 0⟩ ∧ out.exports.values.lookup "w" = none :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

example {z u} (h : DeclTyped .isabelle mid g group z u) : u = g :=
  ((decl_iff (by lem_rfl) generated (by lem_rfl)).mp h).2

/-- The qualified import still has a value. An unqualified reference
cannot fall back to it, even if the client proposes a different scheme. -/
theorem no_fallback : ¬∃ k a, mid.visible.Resolves ["x"] k ∧ g.known k a := by
  have step : DeclTyped .isabelle opened g pair mid g := .atomic paired (.inactive (by lem_rfl)) (.nil g)
  exact unavailable (by lem_rfl) vars (by lem_rfl) step (by decide) (by lem_rfl) _ (.head _)

private def run (t : Surface.Target) (post : String) : Option (List Bool) :=
  (Standard.linkSources t [("prior.lem", prior.source), ("demo.lem", demo.source ++ "\n" ++ post)]).toOption.map
    fun b => b.development.claims.map Claim.run

#guard run .hol "assert a : x assert b : y assert c : p x let z = f true" == some [false, true, true]
#guard run .isabelle "assert a : Prior.x" == some [true]
#guard run .isabelle "let z = x" == none
#guard run .isabelle "let z = p true" == none

private def alternative := "let {isabelle} (x,y) = (true,false) assert a : x assert b : y"
#guard run .hol alternative == some [false, true]
#guard run .isabelle alternative == some [true, false]

-- Re-export the group over imported values and a type abbreviation.
-- Each key resolves to Demo on both targets. Only HOL has implementations.
private def reexport (t : Surface.Target) : Bool := Id.run do
  let src := "import Maybe\n" ++ demo.source.replace "type w;" "type w; check chk;"
  let prev := prior.source ++ " let chk = true let pos_witness = true let f = true type w = bool"
  let .ok b := Standard.linkSources t [("maybe.lem", "type maybe 'a = Nothing | Just of 'a"),
    ("prior.lem", prev), ("demo.lem", src), ("via.lem", "include import Demo")] | return false
  let ns := publicNames b.development.exports
  let keys := ["x", "y", "p", "f", "chk", "pos_witness"]
  return keys.all (fun x =>
      let k := ["Demo", x]
      ((ns.resolve default ["Via", x]).toOption.map Subtype.val) == some k &&
        (b.development.world.lookup k).isSome == (t == .hol)) &&
    ns.constructorAt ["Via", "pos_witness"] == some ["Demo", "pos_witness"] &&
    ns.typeAt ["Via", "w"] == some ⟨["Demo"], "w", 0, 0⟩ &&
    (ns.typeBindingAt ["Via", "w"]).isNone && (ns.typeBindingAt ["Prior", "w"]).isSome &&
    !(Standard.linkAfter b [("use.lem", "open import Prior Via let bad : w = true")]).isOk &&
    (Standard.linkAfter b [("use.lem", "open import Prior Via let good : Prior.w = true")]).isOk

#guard reexport .hol && reexport .isabelle

private def reserved (text : String) : Option (List String) := do
  let .ok b := Standard.linkSources .isabelle [("a.lem", "type box = Box of bool type t = | C"),
    ("b.lem", "open import A let {hol} " ++ text)] | none
  return (← b.development.exports.lookup "B").exports.values.map Prod.fst

#guard reserved "Box x = Box false" == some ["x"]
#guard reserved "((C, [y]) as both) = (C,[true])" == some ["y", "both"]
#guard reserved "(Box, y) = (false,true)" == some ["Box", "y"]
#guard reserved "F x = x" == some ["F"]
#guard reserved "(C, _) = (C,true)" == some []

-- A rule for a different predicate does not acquire a witness constructor.
private def mixed := lem_files% ["mixed.lem" =>
"indreln {hol} [p : bool -> bool witness type w;] and [q : bool -> bool]
pos : forall x. true ==> p x
and other : forall x. true ==> q x"]

private abbrev m := (mixed.val[0]'(by decide)).decls[0]'(by decide)

example : reservations root m.val = some ["p", "q", "pos_witness"] := by lem_rfl
example : reservations out m.val = none := by lem_rfl

-- Missing arity evidence cannot turn a constructor into a variable.
private def tagged : Namespace :=
  .table [] [("X", ["A", "C"])] [] {constructors := [["A", "C"]]}

example : patternReservations tagged ⟨default, .app ⟨⟨default, "X"⟩, []⟩ []⟩ = none := by lem_rfl

run_cmd do
  for n in [``checked, ``traced, ``shadows, ``no_fallback, ``decl_iff, ``trace_iff, ``lookup, ``unavailable, ``constructor,
      ``witness, ``relations, ``destructure, ``binders, ``Action.inactive_effect] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.Inactive.Tests

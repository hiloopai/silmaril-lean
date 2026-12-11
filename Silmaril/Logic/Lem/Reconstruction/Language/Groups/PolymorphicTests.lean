module

import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Emit
import Silmaril.Logic.Lem.Reconstruction.Language.Files
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Rigid generated modes and nominal witness fields -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.PolymorphicTests
open Core Elaboration
open Indreln.Source (addArg noArgs)
open scoped Shallow

private def input := lem_files% ["probe.lem" =>
"indreln [Copy : forall 'a. 'a -> 'a -> bool; solve : input -> output -> list]
Step : forall x. true ==> Copy x x"]

private abbrev file := input.val[0]'(by decide)
private abbrev decl := file.decls[0]'(by decide)
private abbrev ms := match decl.val with | .relations _ ms _ => ms | _ => []
private abbrev rs := match decl.val with | .relations _ _ rs => rs | _ => []
private abbrev sel : Selection := ⟨.hol, some {}⟩
private abbrev scope := sel.scope [] file "Probe"
private abbrev A : Ty 1 := .param 0
private abbrev sig : Indreln.Signature 1 ms.length := fun _ => ⟨2, fun _ => A⟩

private def group : Relations {} scope ms rs where
  nonempty := by decide
  distinct := by decide
  labels := by decide
  params := ["a"]
  rigid := by decide
  header := .plain (Indreln.predicateTypes sig)
  fresh _ := ⟨rfl, rfl, rfl, rfl⟩
  fits _ _ := ⟨rfl, fun _ h => nomatch h⟩
  typed i := by
    cases Fin.eq_zero i
    exact ⟨rfl, by decide, .arr (.var 0) (.arr (.var 0) (.bool rfl))⟩
  sig _ := sig
  predicate _ _ := rfl
  rule _ k := by
    cases Fin.eq_zero k
    exact ⟨fun _ => A, by decide, fun i _ h => by cases Fin.eq_zero i; contradiction, (0 : Fin 1), rfl, rfl⟩
  covers _ i := by cases Fin.eq_zero i; exact ⟨(0 : Fin 1), rfl⟩

private def mode (i j) : Indreln.Source.Request ms sig i j := by
  cases Fin.eq_zero i
  cases Fin.eq_zero j
  exact ⟨addArg true (addArg false (noArgs false .list)),
    .arrow (.mk rfl) (.arrow (.mk rfl) (.simple (by decide) (.mk rfl)))⟩

private def requests : group.Requests where
  requested := by decide
  index := ()
  plain := rfl
  dicts := rfl
  children _ := []
  calls k := by cases Fin.eq_zero k; exact .guard .bool
  arguments k e h := by
    cases Fin.eq_zero k
    cases h with
    | head => exact .ident (by decide)
    | tail _ h => cases h with
      | head => exact .ident (by decide)
      | tail _ h => cases h
  checker i bad := by cases Fin.eq_zero i; contradiction
  dependencies _ _ bad := by cases bad
  mode := mode
  allowed i j bad := by cases Fin.eq_zero i; cases Fin.eq_zero j; contradiction
  profile := .lists rfl (by intro i j; cases Fin.eq_zero i; cases Fin.eq_zero j; exact ⟨rfl, rfl⟩)

private def exports : group.Exports := .generated requests (by lem_rfl) (by
  intro x h
  cases h with
  | head => exact ⟨⟨rfl, rfl, rfl, rfl⟩, by lem_rfl⟩
  | tail _ h => cases h)

private def installed : Installed .hol {} scope decl exports.publication exports.publish where
  plan := group.plan (sp := decl.span) (ts := .all)
  header := .groups (.relations group exports (by decide))
  terms := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    all_goals intro _
    · exact ⟨.bool, trivial⟩
    · exact ⟨.var (ls := ["x", "Copy"]) (i := (0 : Fin 2)) rfl rfl, trivial⟩
    · exact ⟨.var (ls := ["x", "Copy"]) (i := (0 : Fin 2)) rfl rfl, trivial⟩

private abbrev key := ["Probe", "solve"]
private abbrev next := scope.install exports.publication decl.val
private abbrev ns : Namespace := .table [] [] [("Alias", next.exports)] {}
private abbrev path : Surface.Path := ⟨⟨default, "Alias"⟩, [⟨default, "solve"⟩]⟩
private abbrev generated : Scheme := ⟨1, .arr A (.list A)⟩

theorem typed : DeclTyped .hol scope {} decl next exports.publish :=
  .atomic (js := [.install scope decl exports.publication])
    (.install rfl (by lem_rfl) rfl (by lem_rfl) rfl (by intro h; contradiction) rfl)
    (.install (by lem_rfl) rfl) (.cons (.install (installs_iff.mpr ⟨installed⟩)) (.nil _))

private theorem resolves : ns.Resolves (components path) key :=
  .child (m := next.exports) rfl (by lem_rfl) (.value (by lem_rfl))

private theorem scheme : exports.publish.known key generated := by lem_rfl

private abbrev client : Demand :=
  ⟨["b", "a"], [], Fin.elim0, .arr (.param 1) (.list (.param 1)), [], false⟩

/-- A qualified import under another module name preserves the
original parameter spelling, even in a larger telescope. -/
theorem rigid : client.Judges exports.publish ns (.ident path) := by
  refine .global (ps := client.params) (ls := []) (Γ := Fin.elim0) (s := generated) (fun _ => .param (1 : Fin 2)) rfl resolves scheme ?_
  refine ⟨rfl, ?_⟩
  intro i
  cases Fin.eq_zero i
  exact ⟨(1 : Fin 2), rfl, rfl⟩

private abbrev direct : Demand := ⟨[], [], Fin.elim0, .arr .bool (.list .bool), [], false⟩

private def forged : direct.Tree exports.publish ns (.ident path) :=
  let r : Ref exports.publish.frag 0 := ⟨generated, ⟨key, scheme⟩, fun _ => .bool⟩
  .global (ps := []) (ls := []) (Γ := Fin.elim0) r rfl resolves (Store.symbol r.sym)

theorem concrete : ¬ Scoped forged := by
  rintro ⟨_, args⟩
  obtain ⟨j, _⟩ := args (0 : Fin 1)
  exact j.elim0

/-- The same rule-local type cannot be stored in a nullary witness. -/
theorem varying : ¬ Indreln.Source.Adapter.Polymorphic.Fixed (group.shape () requests.children) :=
  by decide +kernel

run_cmd do
  for n in [``typed, ``rigid, ``concrete, ``varying, ``Relations.Requests.fixed, ``Relations.Exports.of_program] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.PolymorphicTests

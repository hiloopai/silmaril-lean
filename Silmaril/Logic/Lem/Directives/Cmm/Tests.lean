module

import all Silmaril.Logic.Lem.Directives.Cmm.Examples
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Directives.Cmm.Linked
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Directives.Cmm.Tests
open Elaboration Shallow
set_option maxRecDepth 65536

-- Neither the opt-in by itself nor the quantifier by itself is enough.
private def p := (success (Standard.prepare .hol Examples.src.val) (by lem_rfl)).val

example : !(linkFilesWith _ _ (adapter p).hooks Examples.src.val).isOk := by lem_rfl
example : !(Standard.linkFiles .hol Examples.src.val (some Standard.fullPredicates)).isOk := by lem_rfl
example : (Examples.hol.files.jobs.filter Standard.foreignSite).length = 2 := by lem_rfl
example : (Examples.isa.files.jobs.filter Standard.foreignSite).length = 0 := by lem_rfl

private def changed := lem_files% ["cmm.lem" =>
  "val countable : forall 'a. set 'a -> bool
   let {isabelle} countable s = false
   declare hol target_rep function countable = `countable`"]

private def isa := changed.standard .isabelle (by lem_rfl)

example : (checkIsabelle? isa.development .countable).isNone := by lem_rfl

-- Even an equal body must be excluded on HOL to witness the selector split.
private def both := lem_files% ["cmm.lem" =>
  "val minimal_elements : forall 'a. set 'a -> set ('a * 'a) -> set 'a
   let {isabelle; hol} minimal_elements s r = s"]

example : (checkIsabelle? (both.standard .isabelle (by lem_rfl)).development .minimal).isNone := by lem_rfl

-- Rejection by the site checker precedes any demand for quantifiers.
private def refuses (o : Op) (ty text : String) : Bool :=
  let src := "val " ++ o.name ++ " : " ++ ty ++ "\ndeclare hol target_rep function " ++ o.name ++ " " ++ text
  match (parseSources [("cmm.lem", src)]).bind fun fs =>
      (Standard.prepare .hol fs).bind fun plan =>
        (linkFilesWith _ _ (adapter plan).hooks fs).map fun _ => () with
  | .ok _ => false
  | .error err => err.message.contains "invalid Cmm HOL4 representation"

#guard refuses .countable "forall 'a. set 'a -> bool" "= `minimal_elements`"
#guard refuses .countable "forall 'a. set 'a -> bool" "s = `countable` s"
#guard refuses .countable "set bool -> bool" "= `countable`"
#guard refuses .countable "forall 'a. 'a -> bool" "= `countable`"
#guard refuses .minimal "forall 'a. set 'a -> set ('a * 'a) -> set 'a" "= `countable`"
#guard refuses .minimal "forall 'a. set ('a * 'a) -> set 'a -> set 'a" "= `minimal_elements`"

-- A loop is allowed. An outside predecessor cannot remove a member.
example : Minimal (fun x : Bool => x) (fun _ => true) true := ⟨rfl, fun _ h _ => h.symm⟩

run_elab do
  for decl in [``body_law, ``hooks, ``HOLSite.target, ``Equation.same, ``agrees_of_identifiers, ``countable_aid,
      ``countable_agrees_iff, ``minimal_agrees_iff, ``Examples.changed_countability,
      ``Examples.changed_minimal, ``Examples.use_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

end Silmaril.Logic.Lem.Directives.Cmm.Tests

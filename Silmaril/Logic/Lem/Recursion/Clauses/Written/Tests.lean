module

import Silmaril.Logic.Lem.Recursion.Clauses.Written.Read
import Silmaril.Logic.Lem.Recursion.Clauses.Pats3
meta import Silmaril.Logic.Lem.Recursion.Clauses.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Clauses.Pats3
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed
import all Silmaril.Logic.Lem.Standard.Carriers
meta import Lean.Util.CollectAxioms

/-! # Four recursive declarations and six original operands from Pats3 -/

namespace Silmaril.Logic.Lem.Recursion.Clauses.Written.Tests
open Elaboration Pats3

def jobs (isa allow : Bool) : List (Nat × Bool) :=
  let b := (linked isa).development
  let p := plan isa
  let grant := if allow then Pattern.Source.Completion.parameter ((Component.refl (D := p.types) (policy isa)).rules)
    else fun _ => none
  let read := bundle p (std isa) (usingParams isa).hooks grant
  (CrossTarget.Scheduled.sites b.files).filterMap fun a =>
    if a.decl.val matches .value (.recursive ..) then
      some ((Reconstruction.Whole.operands a.decl.val).length,
        (read.install (a.through.rules_eq.symm.trans b.files.extension.rules_eq)
          (a.through.types_eq.symm.trans b.files.extension.types_eq) a.install).isSome)
    else none

open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

theorem singles (isa : Bool) :
    (jobs isa true).take 3 = [(1, true), (1, true), (1, true)] := by cases isa <;> lem_rfl

theorem noMiss (isa : Bool) :
    (jobs isa false).take 3 = [(1, true), (1, false), (1, true)] := by cases isa <;> lem_rfl

private def bools := lem_files% ["walk.lem" => "
let rec visit (x :: xs) = if keep x then visit xs else false
    and keep (x : bool) = x
    and visit [] = true"]

private def groupCheck (isa : Bool) : Check (List Bool) :=
  (Standard.prepare (Pats3.target isa) bools.val).bind fun p =>
    let inc := Component.right (D := p.types) (a := rules (Pats3.target isa)) (b := p.rules) rfl
    let hooks := (adapter p).hooks
    (linkFilesWith _ _ hooks bools.val).map fun b =>
      let R := bundle p inc hooks
      (CrossTarget.Scheduled.sites b.files).map fun a => (R.install
        (a.through.rules_eq.symm.trans b.files.extension.rules_eq)
        (a.through.types_eq.symm.trans b.files.extension.types_eq) a.install).isSome

theorem strictGroup (isa : Bool) : groupCheck isa = .ok [true] := by cases isa <;> lem_rfl

#guard [true,false].all fun isa => jobs isa true == [(1, true), (1, true), (1, true), (3, true)]

#guard [true,false].all fun isa => jobs isa false == [(1, true), (1, false), (1, true), (3, true)]

run_elab do
  for name in [``Single.unique, ``Three.unique, ``Three.valid, ``Single.valid, ``reader, ``designated,
      ``singles, ``noMiss, ``strictGroup] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Clauses.Written.Tests

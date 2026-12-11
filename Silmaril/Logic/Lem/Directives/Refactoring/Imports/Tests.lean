module

import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Aliases
import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Check
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Directives.Refactoring.Imports.Check
meta import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Check
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Directives.Refactoring.Imports
open Elaboration Shallow Transform

set_option maxRecDepth 60000

example : migrations.length = 47 ∧ (migrations.map Prod.fst).Nodup := by decide +kernel

private def fs := lem_files% ["base.lem" =>
  "val yes : bool -> bool let yes b = true val no : bool -> bool let no b = false"]
private def gs := lem_files% ["migration.lem" => "import Base let lem_transform answer = Base.yes"]

private def base := fs.standard .hol (by lem_rfl)
private def out := success (suffix base.prepared.hooks base.development gs.val) (by lem_rfl)

private def key := ["Migration", "answer"]
private def rule := Rule.alias ["Base", "yes"]

/-- Both imported symbols have the same scheme. Only one agrees. -/
private def witness : Certificate out.val.val key rule :=
  (certify out.val.val key rule).toOption.get (by lem_rfl)

example : !(certify out.val.val key (.alias ["Base", "no"])).isOk := by lem_rfl
example : !(certify out.val.val key (.alias key)).isOk := by lem_rfl
example : !(certify out.val.val ["Base", "yes"] rule).isOk := by lem_rfl
example : !(Transform.check out.val.val).isOk := by lem_rfl

run_elab do
  for decl in [``witness, ``Equation.original, ``Equation.targets, ``equation?, ``suffix,
      ``Transform.check, ``Checked.vacant, ``Checked.binary, ``Checked.constructor] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

end Silmaril.Logic.Lem.Directives.Refactoring.Imports

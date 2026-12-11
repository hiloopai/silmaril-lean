module

import all Silmaril.Logic.Lem.Pattern.Source.Completion.Listed
import all Silmaril.Logic.Lem.Reconstruction.Whole.Report.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Pattern.Source.Completion.Listed
meta import Lean.Util.CollectAxioms

/-! # A single reading of partial matches across two imports -/

namespace Silmaril.Logic.Lem.Pattern.Source.Completion.ListedTests
open Core Elaboration Reconstruction
open scoped Shallow
set_option maxRecDepth 65536
set_option Elab.async false

private def sources := lem_files% ["app.lem" => "open import Middle
  let result = middle [true]",
  "model/middle.lem" => "import Base
  val middle : list bool -> bool
  let middle xs = match xs with [x] -> Base.pick x end",
  "model/base.lem" => "val pick : bool -> bool
  let pick b = match b with true -> true end"]

variable (isa : Bool)
private def target : Surface.Target := if isa then .isabelle else .hol
private def p := (Shallow.success (Standard.prepare (target isa) sources.val) (by cases isa <;> lem_rfl)).val
private def linked := (sources.link _ _ (p isa).pointHooks (by cases isa <;> lem_rfl)).development

private def allow : Permit (p isa).patterns (p isa).pointRules
  | .cases (some _) _ => some ⟨(p isa).rules, (Component.refl (D := (p isa).types) (p isa).pointRules).rules⟩
  | _ => none

private def R (files : List String) (grant : Bool) :=
  let i := Partial.component (p isa).patterns (p isa).rules (p isa).types
  Listed.reader (p isa) i files (L := Whole.Alignment.ordinary.install) (fun _ _ _ => none)
    (p isa).pointHooks (if grant then allow isa else fun _ => none) none 32

private def imports := ["model/base.lem","model/middle.lem"]

private theorem complete : ((R isa imports true).readBuild? (linked isa) rfl rfl).isSome := by
  cases isa <;> lem_rfl

private def missed (files : List String) (grant := true) : List String :=
  (((R isa files grant).report (linked isa) rfl rfl).filter (!·.accepted)).map (·.filename)

#guard [false, true].all fun b =>
  missed b ["app.lem"] == imports && missed b imports false == imports &&
  missed b ["model/middle.lem","base.lem"] == ["model/base.lem"] &&
  missed b ["model/base.lem","middle.lem"] == ["model/middle.lem"] &&
  missed b imports == [] && missed b (imports.reverse ++ imports) == []

private theorem missingImport : ((R isa ["app.lem","model/middle.lem"] true).readBuild? (linked isa) rfl rfl).isNone := by
  cases isa <;> lem_rfl

-- The second RHS starts in Base and ends in Middle. Both names
-- are permitted, but no single file issued the whole match.
private def splitRows := lem_files% ["model/base.lem" => "val choose : list bool -> bool
  let choose xs = match xs with [] -> true | [x] -> (x
# 1 \"model/middle.lem\"
  ) end"]

private def spliced := (splitRows.link _ _ (p isa).pointHooks (by cases isa <;> lem_rfl)).development

private theorem laterEndpoint : ((R isa imports true).readBuild? (spliced isa) rfl rfl).isNone := by
  cases isa <;> lem_rfl

private def middle := (Shallow.value? (linked isa) ["Middle","middle"] ⟨0, .arr (.list .bool) .bool⟩).get
  (by cases isa <;> lem_rfl)
private theorem value (b : Bool) : (middle isa).apply Fin.elim0 [b] = b := by
  cases isa <;> cases b <;> lem_rfl
private theorem miss : (middle isa).apply Fin.elim0 [] = false := by cases isa <;> lem_rfl

run_cmd do
  for name in [``Listed.Tag.permitted, ``Listed.licensed, ``Listed.realizes, ``complete, ``missingImport,
      ``laterEndpoint, ``value, ``miss] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"

end Silmaril.Logic.Lem.Pattern.Source.Completion.ListedTests

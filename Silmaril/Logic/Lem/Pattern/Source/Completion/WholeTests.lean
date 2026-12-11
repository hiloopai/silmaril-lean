module

import all Silmaril.Logic.Lem.Pattern.Source.Completion.Whole
import all Silmaril.Logic.Lem.Reconstruction.Whole.Report.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Silmaril.Logic.Lem.Sugar.Source.Meaning.Read
import all Silmaril.Logic.Lem.Sugar.Standard.Defs

/-! # Completion grants at the issuing file and at the actual do symbol -/

namespace Silmaril.Logic.Lem.Pattern.Source.Completion.WholeTests
open Core Elaboration Reconstruction
open scoped Shallow
set_option maxRecDepth 65536
set_option Elab.async false

variable (isa : Bool)

private def target : Surface.Target := if isa then .isabelle else .hol

private def args := lem_files% ["app.lem" => "import Lib
  val choose : list bool -> bool
  let choose [x] = Lib.tag x",
  "lib.lem" => "val tag : bool -> bool let tag x = x"]

private def params := (Shallow.success (Standard.prepare (target isa) args.val) (by cases isa <;> lem_rfl)).val
private def linked := (args.link _ _ (params isa).parameterHooks (by cases isa <;> lem_rfl)).development

private def patterns (root : String) (grant : Bool) :=
  let p := params isa
  let i := Partial.Parameter.component p.patterns p.rules p.types
  let perm := parameter (Component.refl (D := p.types) p.parameterRules).rules
  Scoped.reader p i root (L := Whole.Alignment.ordinary.install) (fun _ _ _ => none)
    p.parameterHooks (if grant then perm else fun _ => none) none 16

theorem parameterCovered : ((patterns isa "app.lem" true).readBuild? (linked isa) rfl rfl).isSome := by
  cases isa <;> lem_rfl

theorem wrongFile : ((patterns isa "lib.lem" true).readBuild? (linked isa) rfl rfl).isNone := by
  cases isa <;> lem_rfl

theorem noGrant : ((patterns isa "app.lem" false).readBuild? (linked isa) rfl rfl).isNone := by
  cases isa <;> lem_rfl

private def blocks := lem_files% ["block.lem" => "open import Lib
  let onMiss = do M true <- [false]; in [true] end",
  "lib.lem" => "module M = struct
    type t 'a = list 'a
    val return : forall 'a. 'a -> list 'a
    let return x = [x]
    val bind : forall 'a 'b. list 'a -> ('a -> list 'b) -> list 'b
    let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]
  end"]

-- Install two copies of the same primitive. The earlier symbol
-- denotes the same point but cannot certify the issued term.
private def prep := (Shallow.success (Standard.prepare (target isa) blocks.val) (by cases isa <;> lem_rfl)).val
private def base := Sugar.Standard.extendBasis (pointBasis (prep isa)) (prep isa).rules
private def first := Sugar.Standard.original (pointBasis (prep isa)) (prep isa).rules (D := (prep isa).types)
private def second := Sugar.Standard.original (pointBasis (prep isa)) (base isa) (D := (prep isa).types)
private def hook :=
  let p := prep isa
  letI := p.types
  let m := Sugar.Standard.completion p HOL.Pointed.point
  Sugar.Standard.completeDo p (pointBasis p) ((Basis.onSelf m).hom _ .fresh)
    (Sugar.Standard.extendComponent (pointBasis p) (first isa)) (p.adapter _ ((first isa).trans (second isa)))

private def dev := (blocks.link _ _ (hook isa) (by cases isa <;> lem_rfl)).development

private def accepts (which : Option Bool) :=
  let p := prep isa
  let choices := which.map fun actual =>
    if actual then rightPoint p (base isa)
    else includeThrough (second isa).primitives (rightPoint p p.rules)
  let R := Scoped.reader p ((first isa).trans (second isa)) "block.lem" (L := Whole.Alignment.ordinary.install)
    (fun _ _ _ => none) (hook isa) (fun _ => none) choices 16
  ((R.report (dev isa) rfl rfl).filter (·.filename == "block.lem")).map (·.accepted)

theorem original : accepts isa (some true) = [true] := by cases isa <;> lem_rfl
theorem other : accepts isa (some false) = [false] := by cases isa <;> lem_rfl
theorem noSymbol : accepts isa none = [false] := by cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Pattern.Source.Completion.WholeTests

module

import Silmaril.Logic.Lem.Pattern.Source.Whole.Read
import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Pattern.Source.Whole.Read
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded

/-! # Simultaneous exports with record, vector and case operands -/

namespace Silmaril.Logic.Lem.Pattern.Source.Whole.MixedTests
open Elaboration Reconstruction Reconstruction.Whole
open Reconstruction.Expression.Read.Combined
open scoped Shallow

private def files := lem_files% [
  "sample.lem" => "let (v,u) = match true with
    true -> (true,false) | _ -> (false,true) end"]

private def project (isa : Bool) :=
  files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private def all (isa : Bool) :=
  let a := (project isa).prepared
  let R := Guarded.expressions a 16
  R.union (standard a R 16)

example (isa : Bool) :
    let d := project isa
    let A := Guarded.alignment d.prepared Alignment.ordinary.install
    ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (eraseBuild d.development),
      x.Matches (A.union (law d.prepared.patterns A)) :=
  (all isa).covers _ rfl rfl (by cases isa <;> lem_rfl)

private def v := lem_export% (project false).development ["Sample","v"] ⟨0,.bool⟩
private def u := lem_export% (project false).development ["Sample","u"] ⟨0,.bool⟩
example : v.apply Fin.elim0 = true := by lem_rfl
example : u.apply Fin.elim0 = false := by lem_rfl

-- Changing only the operand reader changes admission.
private def trial (t : Surface.Target) : Bool := Id.run do
  let ss := [("base.lem","type r = <| a : bool; b : bool |>
    let <|a=x; b=y|> = <|a=true; b=false|>"),
    ("use.lem","open import Base
    let (v,u) = match x with true -> ([|y;x|].[1],false) | _ -> (false,true) end")]
  let .ok d := Standard.linkSources t ss | return false
  let a := d.prepared
  let plain := (Datatypes.reader a).atTypes a.types
  let mixed := Guarded.reader a plain.install
  let jobs := d.development.files
  let some v := Shallow.value? d.development ["Use","v"] ⟨0,.bool⟩ | return false
  let some u := Shallow.value? d.development ["Use","u"] ⟨0,.bool⟩ | return false
  return ((plain.union (standard a plain)).files? jobs rfl rfl).isNone &&
    ((mixed.union (standard a mixed)).files? jobs rfl rfl).isSome &&
    (show Bool from v.apply Fin.elim0) && !(show Bool from u.apply Fin.elim0)

#guard trial .hol && trial .isabelle

end Silmaril.Logic.Lem.Pattern.Source.Whole.MixedTests

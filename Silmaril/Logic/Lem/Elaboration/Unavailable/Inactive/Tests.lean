module

import all Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Whole
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
import Silmaril.Logic.Lem.Reconstruction.Whole.Report.Thms

/-! # Other-target bodies and printers in Classes3

Adapted from rems-project/lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd, tests/backends/classes3.lem:10–14.
The isolated HOL4 body returns a Boolean to avoid importing Num.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Tests
open scoped Shallow
set_option maxRecDepth 65536

private def files := lem_files% ["classes3.lem" => "
val inst_hol : bool -> bool
let {hol} inst_hol _ = false

val inst_coq : bool -> nat
declare coq target_rep function inst_coq = `XXXX`"]

variable (isa : Bool)
private def linked := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
private def R := Reconstruction.Expression.Read.Combined.Guarded.reader (linked isa).prepared Whole.install

theorem covered : ((R isa).readBuild? (linked isa).development rfl rfl).isSome := by
  cases isa <;> lem_rfl

private def headers (job : Job) : List String :=
  match job with
  | .install s d p => ((Whole.header? (if isa then .isabelle else .hol) s d p).map (·.name.val)).toList
  | _ => []

theorem selected : ((linked isa).development.files.jobs.flatMap (headers isa)) =
    (if isa then ["inst_hol", "inst_coq"] else ["inst_coq"]) := by
  cases isa <;> lem_rfl

private def refuses (job : Job) : Bool :=
  match job with
  | .install s d p =>
    let t := if isa then Surface.Target.isabelle else .hol
    let active := if p.unavailable.map Prod.fst == some "inst_coq" then Surface.Target.coq else .hol
    (Whole.header? active s d p).isNone && (Whole.header? t {s with remaining := []} d p).isNone &&
      (Whole.header? t s d {p with awaitUndefined := true}).isNone &&
      (Whole.header? t s d {p with values := ["unissued"]}).isNone
  | _ => true

theorem mutations : (linked isa).development.files.jobs.all (refuses isa) := by cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Tests

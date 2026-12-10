module

import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

namespace Silmaril.Logic.Lem.Library.Adapter.Tests
open Core Elaboration
open scoped Shallow

-- Num.natLess, line 251 of rems-project/lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
private def files := lem_files% ["num.lem" => "val natLess : nat -> nat -> bool"]
private def client := lem_files% ["use.lem" => "include import Num"]
private def lib := lem_standard% files .hol
private def d := lem_resume% lib client
private abbrev op := Symbol.scalar (.comparison .nat .lt)
private def ref := lem_export% d.development ["Use", "natLess"] op.scheme
private def file := files.val.head (by intro h; cases h)
private def spec := file.decls.head (by intro h; cases h)
private def site := fileScope [] (.start lib.prepared.rules lib.prepared.types) file "Num"

private theorem installed : Job.install site spec op.publication ∈ d.development.files.jobs :=
  List.mem_cons_self ..

example : ref.apply Fin.elim0 = (fun (a b : Nat) => decide (a < b)) :=
  standardShallow (e := op) d installed rfl ref (by lem_rfl) Fin.elim0

end Silmaril.Logic.Lem.Library.Adapter.Tests

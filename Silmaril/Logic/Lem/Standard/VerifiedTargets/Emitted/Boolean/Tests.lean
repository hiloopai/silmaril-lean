module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean
open scoped Shallow

private def files := lem_files% ["bool.lem" => "val not : bool -> bool
let not b = match b with true -> false | false -> true end
declare hol target_rep function not x = `~` x
assert wrong : not true"]

private def d := files.standard .hol (by lem_rfl)
private def q := Shallow.namedClaim d.development ["Bool", "wrong"] (by lem_rfl)
private def head := ["hol", "claim", "boolAuxiliary", "wrong", "bool"]
private def fields := head ++ ["app", "const", "bool", "~", "arr", "bool", "bool", "true"]

-- Successfully validating a refutable assertion returns its negative value.
example : (result? d q fields).map Subtype.val = some false := by decide +kernel
example : (result? d q (head ++ ["false"])).isNone = true := by decide +kernel
example : (result? d q (fields.set 7 "other")).isNone = true := by decide +kernel

open Core

example : (readType 4 ["option", "list", "ordering"]).map (fun x => typeFields x.1) =
    some ["option", "list", "ordering"] := by decide +kernel
example : (readType 1 ["option", "bool"]).isNone := by decide +kernel
example : typeFields (.named ⟨["Other"], "maybe", 1, 0⟩ Fin.elim0 (fun _ => .bool)) = ["unsupported"] := by decide +kernel
example : typeFields (.named ⟨["Maybe"], "maybe", 1, 1⟩ (fun _ => 0) (fun _ => .bool)) = ["unsupported"] := by decide +kernel

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean

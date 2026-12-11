module

import Silmaril.Logic.Lem.Directives.Cmm.Adapter
import Silmaril.Logic.Lem.Directives.Cmm.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! The relevant declarations of rems-project/lem 3802cb04, examples/cpp/cmm.lem:147–153.
The original notice is in NOTICES/Lem/LICENSE. -/

namespace Silmaril.Logic.Lem.Directives.Cmm.Tests
open Core Elaboration Shallow
set_option maxRecDepth 65536

private def src := lem_files% ["cmm.lem" => "val countable : forall 'a. set 'a -> bool
let {ocaml; coq; isabelle; tex} countable s = true
declare hol target_rep function countable = `countable`

val minimal_elements: forall 'a. set 'a -> set ('a * 'a) -> set 'a
let {ocaml; coq; isabelle; tex} minimal_elements s r = s
declare hol target_rep function minimal_elements = `minimal_elements`
", "use.lem" => "import Cmm
val test : forall 'a. set 'a -> bool
let test s = Cmm.countable s
val select : forall 'a. set 'a -> set ('a * 'a) -> set 'a
let select s r = Cmm.minimal_elements s r"]

noncomputable section

private def prep := (success (Standard.prepare .hol src.val (some Standard.fullPredicates)) (by lem_rfl)).val
private def hol := (success (linkFilesWith _ _ (adapter prep).hooks src.val) (by lem_rfl)).val
private def isa := (src.standard .isabelle (by lem_rfl)).development

end
end Silmaril.Logic.Lem.Directives.Cmm.Tests

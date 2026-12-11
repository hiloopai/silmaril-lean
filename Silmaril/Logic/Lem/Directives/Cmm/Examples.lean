module

import all Silmaril.Logic.Lem.Directives.Cmm.Linked
public import Silmaril.Logic.Lem.Directives.Cmm.Comparison
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! The relevant declarations of rems-project/lem 3802cb04, examples/cpp/cmm.lem:147–153.
See NOTICES/Lem/LICENSE and NOTICES/Cerberus/cppmem-cmm_csem-NOTICE.txt. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Cmm.Examples
open Core Elaboration Shallow
set_option maxRecDepth 65536

def src := lem_files% ["cmm.lem" => "val countable : forall 'a. set 'a -> bool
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

def prep := (success (Standard.prepare .hol src.val (some Standard.fullPredicates)) (by lem_rfl)).val
def hol := (success (linkFilesWith _ _ (adapter prep).hooks src.val) (by lem_rfl)).val
def isa := (src.standard .isabelle (by lem_rfl)).development

def native (o : Op) : HOLSite hol o :=
  (checkHOL? prep (Component.right (a := rules) (b := prep.rules) rfl) hol o).get (by cases o <;> lem_rfl)

def ordinary (o : Op) : IsabelleSite isa o :=
  (checkIsabelle? isa o).get (by cases o <;> lem_rfl)

theorem isaSets : Sugar.Sets.Realizes isa.world.types :=
  isa.files.extension.types_eq.symm ▸ (src.standard .isabelle (by lem_rfl)).prepared.sets

def client : Op → Key
  | .countable => ["Use", "test"]
  | .minimal => ["Use", "select"]

/-- Check actual imported calls after specializing both templates. -/
def uses (o : Op) : Equation hol (client o) o ((native o).inputs.term o) :=
  (equation? hol (client o) o ((native o).inputs.term o)).get (by cases o <;> lem_rfl)

attribute [local irreducible] hol isa native ordinary uses

theorem use_eq (o : Op) : (uses o).apply = (native o).equation.apply :=
  (uses o).eqn.symm.trans (native o).equation.eqn

theorem changed_countability :
    (native .countable).equation.countable (native .countable).inputs.sets.realizes subsets (fun _ => true) ≠
      (ordinary .countable).equation.countable isaSets subsets (fun _ => true) :=
  countable_differs isaSets _ _

theorem changed_minimal :
    (native .minimal).equation.minimal (native .minimal).inputs.sets.realizes bits (fun _ => true) edge ≠
      (ordinary .minimal).equation.minimal isaSets bits (fun _ => true) edge :=
  minimal_differs isaSets _ _

end
end Silmaril.Logic.Lem.Directives.Cmm.Examples

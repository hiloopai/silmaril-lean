module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Lexical
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Whole operands of original Lem class installations on both targets -/

@[expose] public section
open Silmaril.Logic.Lem
open scoped Shallow
open Core
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Examples
set_option maxRecDepth 60000

def files := lem_files% [
  "check.lem" => "class (C 'a) val tag : 'a -> bool end
class (D 'a) val other : 'a -> bool end
instance (C bool) let tag b = b end
val probe [`ask`] : forall 'a. D 'a, C 'a => 'a -> bool
let probe x = let y = tag x in if y then other x else false
let plain = tag true
let inline {hol;isabelle} ask x = tag x
val paired : forall 'a. C 'a => ('a * 'a) -> bool
let paired (x,_) = tag x"]

def project (isa : Bool) := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
abbrev link (isa : Bool) := CrossTarget.Spine.standard (project isa)
def jobs (isa : Bool) := CrossTarget.Scheduled.sites (link isa).development.files

def inspect (isa : Bool) (a : CrossTarget.Scheduled.Site (link isa).world) :=
  read? (link isa).classes a.install.extension a.scope a.decl a.pub a.rules a.types 32

def find? (isa : Bool) (k : Elaboration.Key) :=
  (jobs isa).attach.find? fun a => k ∈ a.val.pub.values.map a.val.scope.key ∨ k ∈ a.val.pub.subjects

def probe (isa : Bool) := (find? isa ["Check","probe"]).get (by cases isa <;> lem_rfl)

def checked (isa : Bool) := (inspect isa (probe isa).val).get (by cases isa <;> lem_rfl)

theorem lexical (isa : Bool) : (checked isa).2.context.locals = "x" :: Adapter.slots (checked isa).1.q := by
  cases isa <;> lem_rfl

theorem exact (isa : Bool) : law (link isa).classes (checked isa).2.installation :=
  (checked isa).2.matches

theorem reversed (isa : Bool) :
    let a := (probe isa).val
    let h := (checked isa).1
    (header? (link isa).classes a.install.extension a.rules a.types a.scope a.decl a.pub h.sig h.needs.reverse).isNone := by
  cases isa <;> lem_rfl

def key (alt : Bool) := if alt then Adapter.alternative ["Check","probe"] else ["Check","plain"]
def site (isa alt : Bool) := (find? isa (key alt)).get (by cases isa <;> cases alt <;> lem_rfl)

def localBody (isa alt : Bool) :=
  (inspect isa (site isa alt).val).get (by cases isa <;> cases alt <;> lem_rfl)

theorem prefixes (isa alt : Bool) :
    (localBody isa alt).1.key = key alt ∧ (localBody isa alt).1.needs.length = (if alt then 2 else 0) := by
  cases isa <;> cases alt <;> constructor <;> lem_rfl

theorem covered (isa alt : Bool) :
    let a := (site isa alt).val
    Lem.Reconstruction.Whole.Covered (contract (link isa).classes) a.install.extension a.scope a.decl a.pub :=
  (localBody isa alt).2.covered

def paired (isa : Bool) := (find? isa ["Check","paired"]).get (by cases isa <;> lem_rfl)

def withPattern (isa : Bool) :=
  let a := (paired isa).val
  Lexical.read? (project isa).prepared a.rules a.types a.install.extension a.scope a.decl a.pub 32

def structured (isa : Bool) := (withPattern isa).get (by cases isa <;> lem_rfl)

theorem recovers (isa : Bool) : "x" ∈ (structured isa).2.context.locals := by
  cases isa <;> apply of_decide_eq_true <;> lem_rfl

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Examples

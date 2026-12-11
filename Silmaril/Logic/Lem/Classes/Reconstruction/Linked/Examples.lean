module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Read
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A public alias and a later instance with the opposite answer -/

@[expose] public section
open Silmaril.Logic.Lem
open scoped Shallow
open Core
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Examples
set_option maxRecDepth 60000

def files := lem_files% [
  "base.lem" => "class (C 'a) val first : 'a -> bool end
class (D 'a) val second : 'a -> bool end
instance (C bool) let first b = true end
val probe [`ask`] : forall 'a. D 'a, C 'a => 'a -> bool
let probe x = if first true then first x else second x
let early = first true",
  "client.lem" => "open import Base
module B = Base
instance (C bool) let first b = false end
let late = first true"]

def project (isa : Bool) := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
abbrev link (isa : Bool) := CrossTarget.Spine.standard (project isa)

def sig : Elaboration.Signature := ⟨["a"], .arr (.param 0) .bool⟩
def cls (k m : String) : Class := ⟨["Base",k], [(m,sig.result)], false⟩
def needs : List (Requirement 1) := [⟨cls "D" "second",0⟩,⟨cls "C" "first",0⟩]
def path := ["Client","B","ask"]
def probe (isa : Bool) := (definition? (link isa) path sig needs 32).get (by cases isa <;> lem_rfl)

theorem canonical (isa : Bool) : (probe isa).source.value.key = ["Base","probe"] := by cases isa <;> lem_rfl

theorem reversed (isa : Bool) : (definition? (link isa) path sig needs.reverse 32).isNone := by
  cases isa <;> lem_rfl

theorem renamed (isa : Bool) :
    (definition? (link isa) path ⟨["other"], sig.result⟩ needs 32).isNone := by cases isa <;> lem_rfl

def closed (isa after : Bool) :=
  (definition? (link isa) (if after then ["Client","late"] else ["Base","early"]) ⟨[],.bool⟩ [] 32).get
    (by cases isa <;> cases after <;> lem_rfl)

theorem distinct (isa after : Bool) :
    (closed isa after).source.value.apply Fin.elim0 = !after := by cases isa <;> cases after <;> lem_rfl

theorem earlier (isa : Bool) (δ : TyEnv 1) (f g : (δ 0).carrier → Bool) (x : (δ 0).carrier) :
    (probe isa).source.value.apply δ (g,false) (f,false) x = f x := by cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Examples

module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Input
public import Silmaril.Logic.Lem.Library.Lists.Equality.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Dictionary-taking exports, with and without the explicit equality replacement -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists
open Core
open scoped Shallow
set_option maxRecDepth 60000

abbrev elt : Ty 1 := .param 0
abbrev dict : Ty 1 := Library.Lists.eqClass.dict elt
def prefixTy : Ty 1 := .arr dict (binary elt elt .bool)
def distinctTy : Ty 1 := .arr dict (.arr (.list elt) .bool)
abbrev Dict (α : Type) := (α → α → Bool) × (α → α → Bool) × Bool

noncomputable section
variable (isa inlineEq : Bool)

def supply := if inlineEq then some Lem.Standard.fullPredicates else none

def project := (inputs inlineEq).standardWith (target isa) (supply inlineEq)
  (by cases isa <;> cases inlineEq <;> lem_rfl)

abbrev world := (project isa inlineEq).development.world
abbrev types := (project isa inlineEq).prepared.types

def runtime : @Model (types isa inlineEq) (world isa inlineEq).frag :=
  (world isa inlineEq).runtimeAt (project isa inlineEq).development.files.extension.types_eq

def pre := (Shallow.value? (project isa inlineEq).development ["List", "isPrefixOf"] ⟨1, prefixTy⟩).get
  (by cases isa <;> cases inlineEq <;> lem_rfl)
def nodup := (Shallow.value? (project isa inlineEq).development ["List", "allDistinct"] ⟨1, distinctTy⟩).get
  (by cases isa <;> cases inlineEq <;> lem_rfl)

def equ := (Shallow.value? (project isa true).development ["Basic_classes", "unsafe_structural_equality"]
  Library.Basic.Op.structural.scheme).get (by cases isa <;> lem_rfl)

def select (δ : TyEnv 1) (dm : Dict (δ 0).carrier) : (δ 0).carrier → (δ 0).carrier → Bool :=
  if inlineEq then (equ isa).apply δ else dm.1

inductive Op where
  | isPrefixOf | allDistinct

def Op.name : Op → String
  | .isPrefixOf => "isPrefixOf"
  | .allDistinct => "allDistinct"

def Op.plain : Op → Ty 1
  | .isPrefixOf => binary elt elt .bool
  | .allDistinct => .arr (.list elt) .bool

def Op.qualified (o : Op) := scheme ⟨Library.Lists.eqClass, 0⟩ o.plain

def Op.exported : (o : Op) → Shallow.Value (project isa inlineEq).development ["List", o.name] o.qualified.lower
  | .isPrefixOf => pre isa inlineEq
  | .allDistinct => nodup isa inlineEq

def inventory :=
  let p := project isa inlineEq
  let m := p.prepared.classes.readNotes (w := p.development.world) p.development.files.extension.rules_eq
  Classes.Adapter.inventory m (Elaboration.publicNames p.development.exports)

variable (δ : TyEnv 1)

def Op.term (o : Op) : Term (world isa inlineEq).frag Fin.elim0 (.arr dict o.plain) :=
  Indreln.Binders.global (o.exported isa inlineEq).symbol

def Op.expected : (o : Op) → @Val _ (types isa inlineEq) δ (.arr dict o.plain)
  | .isPrefixOf => fun d => Library.Lists.Equality.isPrefixOf (select isa inlineEq δ d)
  | .allDistinct => fun d => Library.Lists.Equality.allDistinct (select isa inlineEq δ d)

def Op.saved (o : Op) := ((world isa inlineEq).bodyAt ["List", o.name]).get
  (by cases isa <;> cases inlineEq <;> cases o <;> lem_rfl)

theorem Op.saved_type (o : Op) : (o.saved isa inlineEq).scheme = o.qualified.lower := by
  cases isa <;> cases inlineEq <;> cases o <;> lem_rfl

def Op.body (o : Op) : Term (world isa inlineEq).frag Fin.elim0 (.arr dict o.plain) :=
  cast (congrArg (Elaboration.Body (world isa inlineEq).frag) (o.saved_type isa inlineEq)) (o.saved isa inlineEq).term

end
end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists

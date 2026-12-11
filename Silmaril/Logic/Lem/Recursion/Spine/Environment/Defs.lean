module

public import Silmaril.Logic.Lem.Recursion.Spine.Environment.Input
public import Silmaril.Logic.Lem.Library.Structural.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Ground symbols for the two original environment equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Environment
open Core
open scoped Shallow
set_option maxRecDepth 60000

abbrev key (x : String) := ["Caml_typedef", x]
abbrev head : TypeCtor := ⟨["Caml_typedef"], "environment_binding", 0, 0⟩
abbrev eb : Ty 0 := .named head Datatype.Adapter.anchor (fun _ => .bool)
abbrev ctor : Ty 0 := .named head Datatype.Adapter.anchor Ty.param
def countTy : Ty 0 := .arr (.list eb) .nat
def shiftTy (a : Ty 0) := Ty.arr .nat (.arr .nat (.arr a a))

/-- The constructor takes the exact empty type vector produced by
specializing a ground nominal. -/
def empty : TyEnv 0 := fun _ => ⟨Bool, false⟩

noncomputable section
variable (isa : Bool)

def project := input.standard (target isa) (by cases isa <;> lem_rfl)
abbrev Binding := @Val _ (project isa).prepared.types Fin.elim0 eb

def tvRef := (Shallow.value? (project isa).development (key "EB_tv") ⟨0, ctor⟩).get
  (by cases isa <;> lem_rfl)
def countRef := (Shallow.value? (project isa).development (key "num_tv") ⟨0, countTy⟩).get
  (by cases isa <;> lem_rfl)
def moveRef := (Shallow.value? (project isa).development (key "shiftEB") ⟨0, shiftTy eb⟩).get
  (by cases isa <;> lem_rfl)
def shiftRef := (Shallow.value? (project isa).development (key "shiftE") ⟨0, shiftTy (.list eb)⟩).get
  (by cases isa <;> lem_rfl)

def tv : Binding isa := (tvRef isa).apply empty
def count : List (Binding isa) → Nat := (countRef isa).apply Fin.elim0
def move : Nat → Nat → Binding isa → Binding isa := (moveRef isa).apply Fin.elim0
def shift : Nat → Nat → List (Binding isa) → List (Binding isa) := (shiftRef isa).apply Fin.elim0

abbrev header (old : List TypeCtor) : Datatype.Header := ⟨["Caml_typedef"], ["environment_binding"], 0, 0, old⟩
def group (old : List TypeCtor) : Datatype.Group (header old) :=
  ⟨fun _ => .variant ["EB_tv", "EB_l"] fun c =>
    if c.val = 0 then ⟨0, Fin.elim0⟩ else ⟨1, fun _ => .atom ⟨.nat, trivial⟩⟩⟩

def family := (project isa).prepared.groups.families[0]'(by cases isa <;> decide +kernel)
def prior := (family isa).schema.header.old
theorem header_eq : (family isa).schema.header = header (prior isa) := by cases isa <;> lem_rfl

def checked : Library.Structural.Source.Checked (project isa).prepared.groups (header (prior isa)) (group (prior isa)) :=
  ⟨family isa, by cases isa <;> lem_rfl, by cases isa <;> lem_rfl, header_eq isa,
    Library.Structural.Source.shape_injective (by cases isa <;> lem_rfl)⟩

def tag (x : Binding isa) := (checked isa).law.test Datatype.Adapter.anchor empty 0 (0 : Fin 2) x

end
end Silmaril.Logic.Lem.Recursion.Spine.Environment

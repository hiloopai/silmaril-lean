module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra.Input
public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Check
public import Silmaril.Logic.Lem.Library.Lists.Extra.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Checked recursive rows and Standard exports of last, init and zipSameLength -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 40000

inductive Op where
  | last | init | zip

def Op.name : Op → String
  | .last => "last"
  | .init => "init"
  | .zip => "zipSameLength"

def declarations := (inputs.val.getLast (by decide +kernel)).decls

variable (d : Op)

def binding : Source.Binding :=
  (declarations.findSome? fun decl => match decl.val with
    | .value (.recursive .all [b]) => if Source.name b == d.name then some b else none
    | _ => none).get (by cases d <;> lem_rfl)

/-- Check the same source rows in a smaller frame where the named
failure function can be interpreted freely. -/
def initial := World.start (Library.Adapter.rules .hol .unit) (Library.Scalar.types .unit)
def basis := Library.Adapter.ownBasis .hol .unit
def failure := Library.Adapter.Symbol.failwith
def imported := initial.extend failure.key failure.scheme
  (Library.Adapter.symbolDefinition basis initial rfl rfl failure).val
def world := imported.extend Cons.key Cons.scheme (Cons.body imported)

def baseScope : Scope :=
  {path := ["List_extra"], visible := .mk [] [("::", Cons.key), ("failwith", failure.key)] []}

abbrev Op.params : Op → List String
  | .zip => ["a", "b"]
  | _ => ["a"]
def Op.elt : (d : Op) → Ty d.params.length
  | .last | .init => Ty.param (0 : Fin 1)
  | .zip => Ty.param (0 : Fin 2)

def Op.ty : (d : Op) → Ty d.params.length
  | .last => unary (Ty.param (0 : Fin 1)) (.param (0 : Fin 1))
  | .init => unary (Ty.param (0 : Fin 1)) (.list (.param (0 : Fin 1)))
  | .zip =>
    let a := Ty.param (0 : Fin 2)
    let b := Ty.param (1 : Fin 2)
    binary a b (.list (.prod a b))

def spec : Surface.Scheme :=
  (declarations.findSome? fun decl => match decl.val with
    | .spec x none ty => if x.val == d.name then some ty else none
    | _ => none).get (by cases d <;> lem_rfl)

def scope :=
  let sig := (Shallow.success (signatureIn baseScope.visible 100 (spec d)) (by cases d <;> lem_rfl)).val
  baseScope.specify d.name none sig.val

def go (ps : List String) : Recur world (scope d).visible ps :=
  synthWith world ((Library.Adapter.standard .hol .unit).expression world rfl rfl) (scope d).visible ps 120

def checked := (Shallow.success (Ordered.lowerWith world (scope d) (go d) (binding d)) (by cases d <;> lem_rfl)).val

abbrev Shape := Σ ps : List String, Ty ps.length × Ty ps.length
def shape : Shape := ⟨_, (checked d).plan.elt, (checked d).plan.sig.result⟩
theorem shape_eq : shape d = ⟨d.params, d.elt, d.ty⟩ := by cases d <;> lem_rfl
def code : Template world.frame (scope d) (binding d) d.params d.elt d.ty :=
  cast (congrArg (fun s : Shape => Template world.frame (scope d) (binding d) s.1 s.2.1 s.2.2) (shape_eq d))
    (checked d).plan.code

/-- The structural certificate is computed from the checked arms. -/
def compiled : Compiled (code d).arms := (compile _).get (by cases d <;> lem_rfl)

open Library.Lists

local instance : TypeModel := world.types

/-- A total choice may depend on the result carrier and the exact
UTF-8 error message. -/
abbrev Failure := (A : HOL.Pointed) → List UInt8 → A.carrier

def standardFailure : Failure := fun A _ => A.point

def Op.message : Op → String
  | .last => "List_extra.last of empty list"
  | .init => "List_extra.init of empty list"
  | .zip => "List_extra.zipSameLength of different length lists"

def Op.bad (op : Op) (err : Failure) (A : HOL.Pointed) : A.carrier :=
  err A op.message.toUTF8.data.toList

def failureModel (err : Failure) : Model (single failure.scheme)
  | _, .fresh, δ => err (δ (0 : Fin 1))

def interpretation (err : Failure) : Model world.frag :=
  (initial.runtime.sum (failureModel err)).sum (world.runtime.reduct Hom.right)

/-- Use the library equation models without changing their error branches. -/
def Op.fn {I : TypeModel} (err : Failure) : (o : Op) → (δ : TyEnv o.params.length) → @Val _ I δ o.ty
  | .last, δ => Extra.last (Op.last.bad err (δ (0 : Fin 1)))
  | .init, δ => Extra.init (Op.init.bad err (listCarrier (δ (0 : Fin 1))))
  | .zip, δ => Extra.zipSameLength (Op.zip.bad err (listCarrier (prodCarrier (δ (0 : Fin 2)) (δ (1 : Fin 2)))))

def expected (err : Failure) : Model (decl d.ty)
  | _, .fresh, δ => d.fn err δ

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def project (isa : Bool) := inputs.standard (target isa) (by cases isa <;> lem_rfl)

def value (isa : Bool) := (Shallow.value? (project isa).development ["List_extra", d.name]
  ⟨d.params.length, d.ty⟩).get (by cases d <;> cases isa <;> lem_rfl)

abbrev types (isa : Bool) := (project isa).prepared.types
abbrev finalWorld (isa : Bool) := (project isa).development.world
def runtime (isa : Bool) : @Model (types isa) (finalWorld isa).frag :=
  (finalWorld isa).runtimeAt (project isa).development.files.extension.types_eq

def term (isa : Bool) : Term (finalWorld isa).frag Fin.elim0 d.ty :=
  Indreln.Binders.global (value d isa).symbol

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra

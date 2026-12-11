module

public import Silmaril.Logic.Lem.Recursion.Spine.Partition.Input
public import Silmaril.Logic.Lem.Library.Structural.Either.Defs
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The allocated sum and the checked partition export -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Partition
open Core Library.Structural
open scoped Shallow
set_option maxRecDepth 40000

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def project (isa : Bool) := inputs.standard (target isa) (by cases isa <;> lem_rfl)
abbrev types (isa : Bool) := (project isa).prepared.types

def ty : Ty 2 := .arr (.list (Either.Source.nominal 0)) (.prod (.list (.param 0)) (.list (.param 1)))

def value (isa : Bool) := (Shallow.value? (project isa).development ["Either", "partitionEither"] ⟨2, ty⟩).get
  (by cases isa <;> lem_rfl)

def family (isa : Bool) := (project isa).prepared.groups.families[0]'(by cases isa <;> decide +kernel)
def prior (isa : Bool) := (family isa).schema.header.old
theorem header_eq (isa : Bool) : (family isa).schema.header = Either.header (prior isa) := by cases isa <;> lem_rfl

abbrev Checked (P : Datatype.Adapter.Prepared) (old : List TypeCtor) :=
  Library.Structural.Source.Checked P (Either.header old) (Either.group old)

/-- Check the names, order and field types against the shared nominal sum. -/
def checked (isa : Bool) : Checked (project isa).prepared.groups (prior isa) :=
  ⟨family isa, by cases isa <;> lem_rfl, by cases isa <;> lem_rfl, header_eq isa,
    Library.Structural.Source.shape_injective (by cases isa <;> lem_rfl)⟩

open Either.Source (params)
open Library.Structural.Source (sizes)
abbrev Input (D : TypeModel) (δ : TyEnv 2) := Either.Source.Input D (k := 0) δ
abbrev Output (δ : TyEnv 2) := List (δ 0).carrier × List (δ 1).carrier
section
variable {P : Datatype.Adapter.Prepared} {old : List TypeCtor} (c : Checked P old) (δ : TyEnv 2)

abbrev Item (δ : TyEnv 2) := (δ 0).carrier ⊕ (δ 1).carrier

/-- Transport the library view to the empty size vector of the parsed type. -/
def reprAt (ν : Fin 0 → Nat) (δ : TyEnv 2) :
    Item δ ≃ @Val _ P.types δ ((Either.header old).self ν 0) :=
  (Either.view c.law δ).symm.trans (Equiv.cast (congrArg (fun s => @Val _ P.types δ ((Either.header old).self s 0))
    (Subsingleton.elim Fin.elim0 ν)))

def rep : Item δ ≃ Input P.types δ :=
  reprAt c sizes (params P.types (k := 0) δ)

def split (xs : List (Item δ)) : Output δ := (xs.filterMap Sum.getLeft?, xs.filterMap Sum.getRight?)

def expected (xs : List (Input P.types δ)) : Output δ :=
  split δ (xs.map (rep c δ).symm)

/-- The independent clauses in the pinned Isabelle library. -/
def Clauses (g : List (Item δ) → Output δ) : Prop :=
  g [] = ([], []) ∧
  (∀ l xs, g (.inl l :: xs) = (l :: (g xs).1, (g xs).2)) ∧
  (∀ r xs, g (.inr r :: xs) = ((g xs).1, r :: (g xs).2))

end

abbrev anchor : Fin 0 → Nat := Datatype.Adapter.anchor
def injectionTy (i : Fin 2) : Ty 2 := .arr (.param i) ((Either.header []).self anchor 0)
def left (isa : Bool) := (Shallow.value? (project isa).development ["Either", "Left"] ⟨2, injectionTy 0⟩).get
  (by cases isa <;> lem_rfl)
def right (isa : Bool) := (Shallow.value? (project isa).development ["Either", "Right"] ⟨2, injectionTy 1⟩).get
  (by cases isa <;> lem_rfl)

/-- Apply the constructors resolved in the *same* linked files,
transporting the result to the empty size vector of the function domain. -/
def inject (isa : Bool) (δ : TyEnv 2) (x : Item δ) : Input (types isa) δ :=
  let α := params (types isa) (k := 0) δ
  let v := x.elim ((left isa).apply α) ((right isa).apply α)
  cast (congrArg (fun ν => @Val _ (types isa) α ((Either.header []).self ν 0)) (Subsingleton.elim anchor sizes)) v

def printers (isa : Bool) := (project isa).development.files.jobs.filterMap fun job =>
  match job with
  | .install s d _ => match identify (target isa) s d.val with
    | some (.term _ p) => some p.token
    | _ => none
  | _ => none

theorem printers_eq (isa : Bool) :
    printers isa = if isa then ["Inl", "Inr", "sum_partition"] else ["INL", "INR"] := by
  cases isa <;> lem_rfl

abbrev finalWorld (isa : Bool) := (project isa).development.world
def runtime (isa : Bool) : @Model (types isa) (finalWorld isa).frag :=
  (finalWorld isa).runtimeAt (project isa).development.files.extension.types_eq

/-- Recover the closed fold retained by the file linker at its original scheme. -/
def saved (isa : Bool) := ((finalWorld isa).bodyAt ["Either", "partitionEither"]).get (by cases isa <;> lem_rfl)
theorem saved_type (isa : Bool) : (saved isa).scheme = ⟨2, ty⟩ := by cases isa <;> lem_rfl
def body (isa : Bool) : Term (finalWorld isa).frag Fin.elim0 ty :=
  cast (congrArg (Elaboration.Body (finalWorld isa).frag) (saved_type isa)) (saved isa).term

def term (isa : Bool) : Term (finalWorld isa).frag Fin.elim0 ty :=
  Indreln.Binders.global (value isa).symbol

end Silmaril.Logic.Lem.Recursion.Spine.Partition

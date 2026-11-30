module

public import Silmaril.Cerberus.Cabs.Syntax.Defs
public import Silmaril.Semantics.Footprint.Defs
public import Silmaril.Semantics.Linking.Relational.Defs

/-! A closed strong link for a C17 function fragment. The syntax intake accepts
file-scope, fixed `(void)` prototypes and definitions returning `int` or `long`.
Bodies are single returns built from integer literals, zero-argument direct
calls and addition. Within each unit a function has one file-scope entry. -/

@[expose] public section
namespace Silmaril.Cerberus.Link

open Silmaril.Semantics
open Silmaril.Semantics.Linking.Relational

/-- Identity of a link input occurrence, supplied by the caller. -/
abbrev UnitId := String

inductive Key where
  | internal (unit : UnitId) (name : String)
  | external (name : String)
  deriving DecidableEq, Repr

/-- The admitted C types are interpreted under x86-64 System V LP64.
The parameter list is fixed at `(void)`. -/
structure ABI where
  result : IntegerType
  deriving DecidableEq, Repr

structure Definition where
  unit : UnitId
  key : Key
  abi : ABI
  deriving DecidableEq, Repr

/-- A used external prototype with no definition in its own translation unit. -/
structure Obligation where
  unit : UnitId
  name : String
  abi : ABI
  deriving DecidableEq, Repr

def Obligation.key (req : Obligation) : Key := .external req.name

abbrev View := Footprint.Rows UnitId Definition Obligation Definition Unit Unit

def keys (view : View) : Footprint.Keys Key :=
  view.keys Definition.key Obligation.key Definition.key

inductive IntakeError where
  | unsupportedDeclaration
  | unsupportedBody
  | duplicateName (name : String)
  | undeclaredCall (name : String)
  deriving DecidableEq, Repr

namespace Intake

structure Entry where
  name : String
  abi : ABI
  internal : Bool
  defined : Bool
  calls : List String

def intType : List Cabs.TypeSpecifier → Except IntakeError IntegerType
  | [.mk _ .int] => .ok (.signed .int)
  | [.mk _ .long] => .ok (.signed .long)
  | _ => .error .unsupportedDeclaration

def header (specs : Cabs.Specifiers) (decl : Cabs.Declarator) :
    Except IntakeError (String × ABI × Bool) := do
  let .mk storage types [] [] [] := specs | throw .unsupportedDeclaration
  let .mk none (.function (.identifier (.mk []) name)
      (.mk [.abstract (.mk [] [.mk _ .void] [] [] []) none] false)) := decl
    | throw .unsupportedDeclaration
  let internal ← match storage with
    | [] | [.extern] => pure false
    | [.static] => pure true
    | _ => throw .unsupportedDeclaration
  return (name.name, ⟨← intType types⟩, internal)

def directCalls : Cabs.Expression → Except IntakeError (List String)
  | .mk _ (.const (.integer _)) => .ok []
  | .mk _ (.call (.mk _ (.ident name)) [] none) => .ok [name.name]
  | .mk _ (.binary .add left right) => return (← directCalls left) ++ (← directCalls right)
  | _ => .error .unsupportedBody

def entry : Cabs.ExternalDeclaration → Except IntakeError Entry
  | .decl (.base (.mk []) specs [.mk _ decl none]) => do
      let (name, abi, internal) ← header specs decl
      if internal then throw .unsupportedDeclaration
      return ⟨name, abi, false, false, []⟩
  | .func ⟨_, .mk [], specs, decl, body⟩ => do
      let (name, abi, internal) ← header specs decl
      let .mk _ (.mk []) (.block [.mk _ (.mk []) (.return_ (some expr))]) := body
        | throw .unsupportedBody
      return ⟨name, abi, internal, true, ← directCalls expr⟩
  | _ => .error .unsupportedDeclaration

end Intake

/-- Project a parsed unit into the generic row inventory. Names are checked in
source order, with the function itself in scope in its body. An unused prototype
contributes no obligation. Internal definitions are available only in their unit. -/
def project (unit : UnitId) (ast : Cabs.TranslationUnit) : Except IntakeError View := do
  let entries ← ast.declarations.mapM Intake.entry
  let mut visible : List String := []
  let mut used : List String := []
  for item in entries do
    if visible.contains item.name then throw (.duplicateName item.name)
    visible := item.name :: visible
    for name in item.calls do
      if !visible.contains name then throw (.undeclaredCall name)
      used := name :: used
  let definitions := entries.filterMap fun item =>
    if item.defined then
      some ⟨unit, if item.internal then .internal unit item.name else .external item.name, item.abi⟩
    else none
  return {
    members := [unit]
    definitions
    requirements := entries.filterMap fun item =>
      if !item.defined && used.contains item.name then some ⟨unit, item.name, item.abi⟩ else none
    exports := definitions.filter fun d => match d.key with
      | .external _ => true
      | .internal _ _ => false
    wires := []
    resources := [] }

inductive Phase where
  | staticLink

structure Receipt where
  required : Obligation
  offered : Definition

/-- C uses one name for candidate selection and checks type compatibility
separately. Distinct owning units are required for this cross-unit receipt. -/
def policy : Footprint.ResolutionPolicy Key UnitId Phase Receipt where
  roles := fun .staticLink consumer provider => consumer ≠ provider
  permits := fun .staticLink consumer provider key receipt =>
    receipt.required.unit = consumer ∧ receipt.offered.unit = provider ∧
    receipt.required.key = key ∧ receipt.offered.key = key ∧
    receipt.required.abi = receipt.offered.abi

/-- All projected obligations must have an exported strong definition with the
same external key and ABI. Check concatenated definition keys before merging
rows so equal copies cannot hide a multiple definition. -/
def Strong (left right : View) : Prop :=
  (left.members ++ right.members).Nodup ∧
  ((left.definitions ++ right.definitions).map Definition.key).Nodup ∧
  ((left.requirements ++ right.requirements).all fun req =>
    (left.exports ++ right.exports).any fun defn =>
      (left.definitions ++ right.definitions).contains defn &&
      defn.unit != req.unit && defn.key == req.key && req.abi == defn.abi) = true

instance (left right : View) : Decidable (Strong left right) := by
  unfold Strong
  infer_instance

structure Witness (left right : View) : Type where
  strong : Strong left right

def check (left right : View) : Option (Witness left right) :=
  if h : Strong left right then some ⟨h⟩ else none

/-- A closed strong link retains the rows, including discharged obligations,
as an inventory of both inputs. -/
def link : LinkRel View View View :=
  ofWitnesses (Witness := Witness) (fun _ _ => Set.univ) (fun left right _ => left.merge right)

structure TranslationUnit where
  unit : UnitId
  ast : Cabs.TranslationUnit
  view : View
  projected : project unit ast = .ok view

/-- The row link pulled back to checked C syntax on both inputs. -/
def linkUnits : LinkRel TranslationUnit TranslationUnit View :=
  comap link TranslationUnit.view TranslationUnit.view id

end Silmaril.Cerberus.Link

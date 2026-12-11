module

public import Silmaril.Logic.Lem.Elaboration.Scope.Defs

/-! # Target selection and effects of Lem declarations

A slot belongs to one canonical subject at one target. Source aliases
are returned separately since they can affect lookup at *every* target.
No entry in a slot is evidence about a Core interpretation.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives

open Surface
open Elaboration (Key selected)

def targets : List Target := [.ocaml, .lem, .hol, .isabelle, .coq, .tex, .html]

/-- Rename lists include the Lem target unless explicitly excluded. -/
def raw (t : Target) : Targets → Bool
  | .all => true
  | .only ts => ts.contains t
  | .except ts => !ts.contains t
  | .nonExec => t != .ocaml

/-- Human-readable outputs retain even declarations excluded from a backend. -/
def displayed (t : Target) (ts : Targets) : Bool :=
  match t with
  | .tex | .html | .lem => true
  | _ => raw t ts

def installs (t : Target) : Directive → Bool
  | .rename ts .. | .renameModule ts .. => raw t ts
  | .asciiRep ts .. | .termination ts .. | .compileMessage ts .. | .patternMatch ts .. =>
      selected t ts
  | .termRep dst .. | .typeRep dst .. | .sorts dst .. => t == dst
  | .flag .. => false

/-- A transformation is installed for Lem too. Target-specific transformations
are rejected during checking. -/
def valueSelected (t : Target) : ValueDef → Bool
  | .transform .all _ => true
  | .transform .. => false
  | .plain ts _ | .inline ts _ | .recursive ts _ => selected t ts

/-- Backend import requests only. Source dependencies use `Surface.File.imports`.
These strings must never be resolved as source modules. -/
def backendImports (t : Target) (file : File) : List String :=
  file.decls.flatMap fun d =>
    match d.val with
    | .backendModules .importOnly ts xs | .backendModules .openImport ts xs
    | .backendModules .includeImport ts xs => if displayed t ts then xs else []
    | _ => []

structure Subject where
  kind : Component
  key : Key
  deriving Repr, BEq

structure BindingInfo where
  key : Key
  /-- Number of curried domains (after alias expansion), or type/length parameters. -/
  arity : Nat
  deriving Repr

/-- The linker supplies a snapshot for this declaration, after any new bindings.
Lookup is qualified and component-specific. -/
abbrev Resolver := Component → Key → Option BindingInfo

inductive Admin where
  | rename (name : String)
  | ascii (name : String) (sourceAlias : Bool)
  | message (text : String)
  | termination (automatic : Bool)
  deriving Repr

inductive Origin where
  | inline | transform | instanceMethod | targetRep
  deriving Repr, BEq

structure Template where
  origin : Origin
  overridable : Bool
  params : List Pattern
  rhs : TermRep
  deriving Repr

structure Family where
  exhaustive : Bool
  params : List Param
  constructors : List Key
  eliminator : Option Key
  deriving Repr

/-- Pending semantic obligations. None grants a new equation, sort constraint,
pattern coverage result or module axiom. -/
inductive Requirement where
  | term (template : Template)
  | typeRep (params : List Param) (rhs : Ty)
  | sorts (annotations : List (Option String))
  | family (family : Family)
  | backend (action : ModuleAction) (names : List String)
  deriving Repr

structure Update where
  span : Span
  subject : Subject
  destinations : List Target
  effect : Admin ⊕ Requirement
  deriving Repr

/-- Register this alias in the *declaring scope*, referring to the same identity.
A restricted ASCII name and a rename have no effect on source lookup. -/
def Update.alias? (u : Update) : Option (String × Subject) :=
  match u.effect with
  | .inl (.ascii name true) => some (name, u.subject)
  | _ => none

structure Presentation where
  renamed : Option String := none
  ascii : Option String := none
  message : Option String := none
  automatic : Option Bool := none
  deriving Repr

structure Obligations where
  term : Option (Located Template) := none
  typeRep : Option (Located (List Param × Ty)) := none
  sorts : Option (Located (List (Option String))) := none
  families : Array (Located Family) := #[]
  backend : Array (Located (ModuleAction × List String)) := #[]
  deriving Repr

structure Slot where
  presentation : Presentation := {}
  obligations : Obligations := {}
  deriving Repr

end Silmaril.Logic.Lem.Directives

module

public import Silmaril.Logic.Temporal.TLA.DataElab.Semantics

/-!
# Alpha-renaming a lexical LET binder: the admitted fragment

The compiled resolver (`Resolution.resolveWith`) and lowering
(`DataElab.Endpoints.lowerAction`) are `partial` and private, so the kernel
cannot unfold them. This file states, as total kernel-visible definitions, what
they do on one small fragment of Surface syntax:

* `Expr` and `Spec` are the fragment: `VARIABLES v₁, …, vₙ` followed by one
  nullary definition whose body uses names, prime, `=`, `#`, `/\` and nullary
  `LET`. `Spec.toSurface` embeds it into `Surface.Module` exactly as the parser
  builds those forms.
* `Spec.resolve` mirrors `Resolution.resolveWith` on the fragment: the same
  declaration sites, binding records, reference table in visit order and
  diagnostics (`conflictingName`, `unknownName`). As in TLA+ (*Specifying
  Systems* §17.1), a declaration may not reuse a name already in scope.
* `Spec.lower` mirrors the action lowering: variables become flexible reads,
  a LET use expands to its definition lowered at its home site, and prime keeps
  the site of the prime node.
* `Spec.rename` renames the LET binder declared at one site, and its uses in
  the LET body, to a new identifier.

`Thms` proves that a rename to a globally fresh identifier keeps the reference
table and changes only the renamed binding's spelling, and keeps the lowered
term, hence lowered satisfaction at every pair of endpoints. That the compiled
passes agree with these definitions is checked only on fixtures, in `Examples`.
See `docs/projects/logic/tla-alpha-renaming.md`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.AlphaRenaming

open Resolution
open Surface (Ident)

/-- The admitted named fragment. -/
inductive Expr where
  | name (spelling : Ident)
  | prime (operand : Expr)
  | eq (left right : Expr)
  /-- `#`, which the resolver reads as the built-in `/=`. -/
  | neq (left right : Expr)
  /-- Infix `/\`, which the resolver reads as the built-in `\land`. -/
  | conj (left right : Expr)
  /-- `LET binder == definition IN body` with one nullary definition. -/
  | letIn (binder : Ident) (definition body : Expr)
  deriving DecidableEq, Repr

/-- `---- MODULE name ----`, `VARIABLES variables`, `definition == body`. -/
structure Spec where
  name : Ident
  variables : List Ident
  definition : Ident
  body : Expr
  deriving DecidableEq, Repr

/-! ## Embedding into parsed Surface syntax -/

def Expr.toSurface : Expr → Surface.Expr
  | .name spelling => .ref (.operator (.ident spelling)) [] []
  | .prime operand => .postfix .prime operand.toSurface
  | .eq left right => .infix (.symbol "=") left.toSurface right.toSurface
  | .neq left right => .infix (.symbol "#") left.toSurface right.toSurface
  | .conj left right => .infix (.symbol "/\\") left.toSurface right.toSurface
  | .letIn binder definition body =>
    .letIn [.definition (.operator .ordinary (.ident binder []) definition.toSurface)]
      body.toSurface

def Spec.toSurface (spec : Spec) : Surface.Module where
  name := spec.name
  extendsModules := []
  units := [.variables spec.variables,
    .definition (.operator .ordinary (.ident spec.definition []) spec.body.toSurface)]

/-! ## Resolution -/

/-- A scope, innermost binding first. -/
abbrev Scope := List Binding

def lookup (scope : Scope) (spelling : Ident) : Option Binding :=
  scope.find? fun binding => binding.name = .ident spelling

/-- The identifier built-ins of the resolver's initial scope, as it records them. -/
def reserved : Scope :=
  ["TRUE", "FALSE", "BOOLEAN", "STRING"].map fun spelling =>
    ⟨.builtin (.ident spelling), .ident spelling, .builtin, [], false⟩

def primeId : BindingId := .builtin (.symbol .postfix "'")
def eqId : BindingId := .builtin (.symbol .infix "=")
def neqId : BindingId := .builtin (.symbol .infix "/=")
def andId : BindingId := .builtin (.symbol .infix "\\land")

/-- Uses in visit order, and bindings in declaration order. -/
abbrev Output := List (Path × Reference) × List Binding

def use (path : Path) (id : BindingId) : Path × Reference := (path, ⟨id, .application⟩)

/-- The LET binding declared at `site`. -/
def letBinding (moduleId : ModuleId) (site : Path) (binder : Ident) : Binding :=
  ⟨.declared ⟨moduleId, site⟩, .ident binder, .operator, [], true⟩

/-- Record the use of a binary built-in after resolving both operands. -/
def binary (path : Path) (op : BindingId) (left right : Except Diagnostic Output) :
    Except Diagnostic Output := do
  let (leftUses, leftBindings) ← left
  let (rightUses, rightBindings) ← right
  return (use path op :: leftUses ++ rightUses, leftBindings ++ rightBindings)

/-- Resolve `expr` at `path` in `scope`. A LET definition does not see its own
binder, and the LET body does. -/
def Expr.resolve (moduleId : ModuleId) : Scope → Path → Expr → Except Diagnostic Output
  | scope, path, .name spelling =>
    match lookup scope spelling with
    | some binding => .ok ([use path binding.id], [])
    | none => .error ⟨⟨moduleId, path⟩, .unknownName (.ident spelling)⟩
  | scope, path, .prime operand => do
    let (uses, bindings) ← operand.resolve moduleId scope (path ++ [.operand 0])
    return (use path primeId :: uses, bindings)
  | scope, path, .eq left right =>
    binary path eqId (left.resolve moduleId scope (path ++ [.operand 0]))
      (right.resolve moduleId scope (path ++ [.operand 1]))
  | scope, path, .neq left right =>
    binary path neqId (left.resolve moduleId scope (path ++ [.operand 0]))
      (right.resolve moduleId scope (path ++ [.operand 1]))
  | scope, path, .conj left right =>
    binary path andId (left.resolve moduleId scope (path ++ [.operand 0]))
      (right.resolve moduleId scope (path ++ [.operand 1]))
  | scope, path, .letIn binder definition body => do
    let site := path ++ [.letDecl 0]
    if let some previous := lookup scope binder then
      throw ⟨⟨moduleId, site⟩, .conflictingName (.ident binder) previous.id⟩
    let binding := letBinding moduleId site binder
    let (definitionUses, definitionBindings) ← definition.resolve moduleId scope (site ++ [.body])
    let (bodyUses, bodyBindings) ← body.resolve moduleId (binding :: scope) (path ++ [.body])
    return (definitionUses ++ bodyUses, binding :: definitionBindings ++ bodyBindings)

/-- Declare the module's variables at `[.unit 0, .member i]`. -/
def declareVariables (moduleId : ModuleId) :
    Scope → List Binding → Nat → List Ident → Except Diagnostic (Scope × List Binding)
  | scope, declared, _, [] => .ok (scope, declared)
  | scope, declared, index, spelling :: rest => do
    let site : Path := [.unit 0, .member index]
    if let some previous := lookup scope spelling then
      throw ⟨⟨moduleId, site⟩, .conflictingName (.ident spelling) previous.id⟩
    let binding : Binding := ⟨.declared ⟨moduleId, site⟩, .ident spelling, .variable, [], false⟩
    declareVariables moduleId (binding :: scope) (declared ++ [binding]) (index + 1) rest

/-- The root module's bindings and reference table, as `CheckedModule` records them. -/
structure Resolved where
  bindings : List Binding
  references : List (Path × Reference)
  deriving DecidableEq, Repr

/-- The scope and bindings after the VARIABLES unit. -/
def Spec.variableScope (moduleId : ModuleId) (spec : Spec) :
    Except Diagnostic (Scope × List Binding) :=
  declareVariables moduleId reserved [] 0 spec.variables

def Spec.resolve (moduleId : ModuleId) (spec : Spec) : Except Diagnostic Resolved := do
  let (scope, variables) ← spec.variableScope moduleId
  let site : Path := [.unit 1]
  if let some previous := lookup scope spec.definition then
    throw ⟨⟨moduleId, site⟩, .conflictingName (.ident spec.definition) previous.id⟩
  let definition : Binding := ⟨.declared ⟨moduleId, site⟩, .ident spec.definition, .operator, [], false⟩
  -- The definition is reserved for freshness checks and kept out of its own body.
  let (uses, bindings) ← spec.body.resolve moduleId scope (site ++ [.body])
  return ⟨variables ++ definition :: bindings, uses⟩

/-! ## Lowering -/

/-- Lower `expr` at `path`. `env` gives each visible name its lowered meaning. -/
def Expr.lower {signature : DataElab.ExternalSignature} (moduleId : ModuleId) :
    List (Ident × DataElab.Term signature) → Path → Expr → Option (DataElab.Term signature)
  | env, _, .name spelling => env.lookup spelling
  | env, path, .prime operand =>
    (operand.lower moduleId env (path ++ [.operand 0])).map (.prime ⟨moduleId, path⟩)
  | env, path, .eq left right => do
    return .eq false (← left.lower moduleId env (path ++ [.operand 0]))
      (← right.lower moduleId env (path ++ [.operand 1]))
  | env, path, .neq left right => do
    return .eq true (← left.lower moduleId env (path ++ [.operand 0]))
      (← right.lower moduleId env (path ++ [.operand 1]))
  | env, path, .conj left right => do
    return .logic .and (← left.lower moduleId env (path ++ [.operand 0]))
      (← right.lower moduleId env (path ++ [.operand 1]))
  | env, path, .letIn binder definition body => do
    let meaning ← definition.lower moduleId env (path ++ [.letDecl 0, .body])
    body.lower moduleId ((binder, meaning) :: env) (path ++ [.body])

/-- Variables read the flexible assignment of their declaration. -/
def Spec.lower {signature : DataElab.ExternalSignature} (moduleId : ModuleId) (spec : Spec) :
    Option (DataElab.Term signature) :=
  spec.body.lower moduleId
    (spec.variables.zipIdx.map fun (spelling, index) =>
      (spelling, .flexible (.declared ⟨moduleId, [.unit 0, .member index]⟩)))
    [.unit 1, .body]

/-! ## Renaming -/

/-- Rename free uses of `old` to `new`. -/
def Expr.subst (old new : Ident) : Expr → Expr
  | .name spelling => .name (if spelling = old then new else spelling)
  | .prime operand => .prime (operand.subst old new)
  | .eq left right => .eq (left.subst old new) (right.subst old new)
  | .neq left right => .neq (left.subst old new) (right.subst old new)
  | .conj left right => .conj (left.subst old new) (right.subst old new)
  | .letIn binder definition body =>
    .letIn binder (definition.subst old new) (if binder = old then body else body.subst old new)

/-- Rename the LET binder whose declaration is at the relative path `site`
(ending in `.letDecl 0`), with its uses in the LET body. `none` if no LET
binder is declared there. -/
def Expr.rename (new : Ident) : Path → Expr → Option Expr
  | _, .name _ => none
  | site, .prime operand =>
    match site with
    | .operand 0 :: site => (operand.rename new site).map .prime
    | _ => none
  | site, .eq left right =>
    match site with
    | .operand 0 :: site => (left.rename new site).map (.eq · right)
    | .operand 1 :: site => (right.rename new site).map (.eq left)
    | _ => none
  | site, .neq left right =>
    match site with
    | .operand 0 :: site => (left.rename new site).map (.neq · right)
    | .operand 1 :: site => (right.rename new site).map (.neq left)
    | _ => none
  | site, .conj left right =>
    match site with
    | .operand 0 :: site => (left.rename new site).map (.conj · right)
    | .operand 1 :: site => (right.rename new site).map (.conj left)
    | _ => none
  | site, .letIn binder definition body =>
    match site with
    | [.letDecl 0] => some (.letIn new definition (body.subst binder new))
    | .letDecl 0 :: .body :: site =>
      (definition.rename new site).map fun definition => .letIn binder definition body
    | .body :: site => (body.rename new site).map (.letIn binder definition)
    | _ => none

/-- Rename the LET binder declared at the module path `[.unit 1, .body] ++ site`. -/
def Spec.rename (new : Ident) (site : Path) (spec : Spec) : Option Spec :=
  (spec.body.rename new site).map fun body => { spec with body }

/-- Whether some LET in `expr` declares `spelling`. -/
def Expr.declares (spelling : Ident) : Expr → Bool
  | .name _ => false
  | .prime operand => operand.declares spelling
  | .eq left right | .neq left right | .conj left right =>
    left.declares spelling || right.declares spelling
  | .letIn binder definition body =>
    binder == spelling || definition.declares spelling || body.declares spelling

/-- `new` is declared nowhere in the module and is not a reserved built-in. The
renamed binder then cannot capture a use or be shadowed. -/
structure Spec.Fresh (spec : Spec) (new : Ident) : Prop where
  not_variable : new ∉ spec.variables
  not_definition : new ≠ spec.definition
  not_reserved : lookup reserved new = none
  not_declared : spec.body.declares new = false

/-- Respell the binding with declaration identity `id`. -/
def respell (id : BindingId) (new : Ident) (bindings : List Binding) : List Binding :=
  bindings.map fun binding => if binding.id = id then { binding with name := .ident new } else binding

def Resolved.respell (resolved : Resolved) (id : BindingId) (new : Ident) : Resolved :=
  { resolved with bindings := AlphaRenaming.respell id new resolved.bindings }

end Silmaril.Logic.Temporal.TLA.AlphaRenaming

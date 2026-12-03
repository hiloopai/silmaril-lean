module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Dictionary.Defs

public import Silmaril.Languages.Python.Core.Closure.Defs

/-! # Explicit local-module manifest

One source run has one closed manifest. The linker checks the supplied module
ASTs before consumer execution. The supported module bodies have only distinct
literal exports, so initialization has no reached effects or Python faults.
There is no ambient search or source execution on import. -/

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LocalModules

open Source (Expr ImportName Module Name Scope Stmt)
open Core.Closure (LocalModule)

def flatName (name : Name) : Bool :=
  let start (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'
  match name.toList with
  | [] => false
  | head :: tail => start head && tail.all (fun c => start c || ('0' ≤ c && c ≤ '9'))

def exportName (name : Name) : Bool :=
  flatName name && !name.startsWith "__"

structure Input where
  name : Name
  origin : String
  source : Module

structure Manifest where
  private mk ::
  entries : List LocalModule

private def export? : Stmt → Option (Name × Core.Module.Dictionary.Atom)
  | .assign name value | .assignTargets [.name name] value => do
    if !exportName name then none else
      return (name, ← Dictionary.atom? value)
  | _ => none

/-- Bound the manifest and its bodies, and require distinct names and exports.
The caller supplies the origin used in import errors. -/
def Manifest.check (inputs : List Input) : Option Manifest := do
  if inputs.length > 32 || !(inputs.map Input.name).Nodup then none else
    let entries ← inputs.mapM fun input => do
      if !flatName input.name || input.origin.isEmpty || input.source.body.length > 32 then none else
        let exports ← input.source.body.mapM export?
        if (exports.map Prod.fst).Nodup then some ⟨input.name, input.origin, exports⟩ else none
    return ⟨entries⟩

def Manifest.resolve (manifest : Manifest) (name : Name) : Option LocalModule :=
  manifest.entries.find? (·.name == name)

inductive Statement where
  | importModule (requested bound : Name)
  | importMembers (requested : Name) (bindings : List ImportName)
  | assertMember (receiver field : Name) (expected : Core.Module.Dictionary.Atom)
  | assertIdentity (left right : Name) (negated : Bool)

def checkedNames (names : List ImportName) : Bool :=
  !names.isEmpty && names.length ≤ 32 &&
    names.all (fun binding => exportName binding.member && flatName (binding.alias.getD binding.member))

inductive Translation (scope : Scope) : Stmt → Statement → Prop where
  | importModule {binding : ImportName}
      (requested : flatName binding.member = true)
      (bound : flatName (binding.alias.getD binding.member) = true) :
      Translation scope (.importModule binding) (.importModule binding.member (binding.alias.getD binding.member))
  | importMembers {requested : Name} {bindings : List ImportName}
      (moduleName : flatName requested = true) (names : checkedNames bindings = true) :
      Translation scope (.importFrom [requested] 0 bindings) (.importMembers requested bindings)
  | assertMember {receiver field : Name} {source : Expr} {expected : Core.Module.Dictionary.Atom}
      (reference : GlobalReference scope receiver) (exported : exportName field = true)
      (literal : Dictionary.atom? source = some expected) :
      Translation scope (.assert_ (.comparison (.attribute (.name receiver) field) [(.eq, source)]) none)
        (.assertMember receiver field expected)
  | assertIs {left right : Name}
      (lhs : GlobalReference scope left) (rhs : GlobalReference scope right) :
      Translation scope (.assert_ (.comparison (.name left) [(.is_, .name right)]) none)
        (.assertIdentity left right false)
  | assertIsNot {left right : Name}
      (lhs : GlobalReference scope left) (rhs : GlobalReference scope right) :
      Translation scope (.assert_ (.comparison (.name left) [(.isNot, .name right)]) none)
        (.assertIdentity left right true)

@[expose] def check (scope : Scope) (moduleNames : List Name) : (source : Stmt) → Option {statement // Translation scope source statement}
  | .importModule binding =>
    if requested : flatName binding.member then
      if bound : flatName (binding.alias.getD binding.member) then
        some ⟨_, .importModule requested bound⟩
      else none
    else none
  | .importFrom [requested] 0 bindings =>
    if moduleName : flatName requested then
      if names : checkedNames bindings then some ⟨_, .importMembers moduleName names⟩ else none
    else none
  | .assert_ (.comparison (.attribute (.name receiver) field) [(.eq, source)]) none => do
    if !moduleNames.contains receiver then none else
    let reference ← globalReference? scope receiver
    if exported : exportName field then
      match literal : Dictionary.atom? source with
      | some expected => some ⟨.assertMember receiver field expected, .assertMember reference exported literal⟩
      | none => none
    else none
  | .assert_ (.comparison (.name left) [(.is_, .name right)]) none => do
    if !(moduleNames.contains left && moduleNames.contains right) then none else
    let lhs ← globalReference? scope left
    let rhs ← globalReference? scope right
    return ⟨_, .assertIs lhs rhs⟩
  | .assert_ (.comparison (.name left) [(.isNot, .name right)]) none => do
    if !(moduleNames.contains left && moduleNames.contains right) then none else
    let lhs ← globalReference? scope left
    let rhs ← globalReference? scope right
    return ⟨_, .assertIsNot lhs rhs⟩
  | _ => none

/-- Receiver candidates affect admission only. The native operand checks
the reached value after global lookup. -/
def Statement.moduleNames (before : List Name) : Statement → List Name
  | .importModule _ bound => bound :: before
  | .importMembers _ bindings =>
    before.filter (fun name => !(bindings.any fun binding => binding.alias.getD binding.member == name))
  | .assertMember .. | .assertIdentity .. => before

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LocalModules

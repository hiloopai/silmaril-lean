module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Dictionary.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! # A method-free module class statement

A base pair is two reached global names. The previous zero/single-base
profile also permits scalar literals. The native builder settles the bases,
implicit module name and body reads; only the final store publishes the class.
An assertion reads the reached class, never a compiler-time value. -/

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ModuleClass

open Source (Scope Expr Stmt)
open Core.Closure
open Core.Closure.Executor (Body)

abbrev layout : Layout := ⟨1, 0, 0⟩
abbrev Code := Body layout

private def done : Code := .ret (.literal .none)

private def assignment? (scope : Scope) (target : String) (source : Expr) :
    Option (String × Class.Read layout) := do
  if Class.reserved target || scope.access target != some .className then none else
    let value ← match source with
      | .name name =>
        if !Class.reserved name && scope.access name == some .className then some (.namespaceName name) else none
      | _ => (Dictionary.atom? source).map .literal
    return (target, value)

private def assignments? (scope : Scope) : List Stmt → Option (Class.Assignments layout)
  | [] => some []
  | .pass :: rest => assignments? scope rest
  | .assign target source :: rest | .assignTargets [.name target] source :: rest => do
    return (← assignment? scope target source) :: (← assignments? scope rest)
  | _ => none

private def base? (scope : Scope) : List Expr → Option (Option (Core.Closure.Executor.Operand layout))
  | [] => some none
  | [.name name] => (globalReference? scope name).map fun _ => some (.readGlobal name)
  | [.integer value] => some (some (.literal (.int value)))
  | [.boolean value] => some (some (.literal (.bool value)))
  | [.none_] => some (some (.literal .none))
  | _ => none

def define? (scope child : Scope) (name : String) (bases : List Expr) (body : List Stmt) : Option Code := do
  if Class.reserved name || child.context.kind != .class_ || body.length > 32 then none else
    let _ ← globalReference? scope name
    let ordered ← match bases with
      | [.name left, .name right] => do
        let _ ← globalReference? scope left
        let _ ← globalReference? scope right
        pure [.readGlobal left, .readGlobal right]
      | _ => (base? scope bases).map Option.toList
    let plan : Class.Plan layout (Core.Closure.Executor.Operand layout) :=
      ⟨name, ordered, ← assignments? child body, none⟩
    return .defineClass (.local 0) plan (.storeGlobal name (.read (.local 0)) done)

structure Use where
  code : Code
  aliasName : Option String := none

private def observableField (field : String) : Bool :=
  (!Class.reserved field && field != "mro") || ["__doc__", "__module__", "__name__"].contains field

private def alias? (scope : Scope) (classes : List String) (target receiver : String) : Option Use := do
  if !classes.contains receiver then none else
    let _ ← globalReference? scope receiver
    let _ ← globalReference? scope target
    return ⟨.storeGlobal target (.readGlobal receiver) done, some target⟩

private def check (observation : Class.Observation) : Use :=
  ⟨.assert (.classObservation observation) done, none⟩

/-- The syntactic candidate list is for admission only. Every observation
checks the live receiver and resolves right-hand names in order. -/
def use? (scope : Scope) (classes : List String) : Stmt → Option Use
  | .assign target (.name receiver) | .assignTargets [.name target] (.name receiver) =>
    alias? scope classes target receiver
  | .assert_ (.unary .not_ (.unary .not_ (.name receiver))) none => do
    if !classes.contains receiver then none else
      let _ ← globalReference? scope receiver
      return check (.truth receiver)
  | .assert_ (.comparison (.name lhs) [(.is_, .name rhs)]) none => do
    if !classes.contains lhs || !classes.contains rhs then none else
      let _ ← globalReference? scope lhs
      let _ ← globalReference? scope rhs
      return check (.same lhs rhs)
  | .assert_ (.comparison (.attribute (.name receiver) field) [(.is_, .none_)]) none => do
    if !classes.contains receiver || !observableField field then none else
      let _ ← globalReference? scope receiver
      return check (.noneField receiver field)
  | .assert_ (.comparison (.attribute (.name receiver) field) [(.eq, expected)]) none => do
    if !classes.contains receiver then none else
      let _ ← globalReference? scope receiver
      if field == "__bases__" || field == "__mro__" then
        let .tuple items := expected | none
        if items.length > 32 then none else
          let names ← items.mapM fun
            | .name name => (globalReference? scope name).map fun _ => name
            | _ => none
          return check (.lineage receiver (field == "__mro__") names)
      else if observableField field then
        return check (.equalField receiver field (← Dictionary.atom? expected))
      else none
  | _ => none

theorem use_if (scope : Scope) (classes : List String) (test : Expr) (yes no : List Stmt) :
    use? scope classes (.if_ test yes no) = none := by
  simp [use?]

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ModuleClass

module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ModuleClass.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LocalModules.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.CompilerBoundary.Thms

/-! # Source-independent consumers of the compiler boundary equations

These compose checked compiler phases only. They do not assert whole compiler
success, parsing, execution reachability or runtime equivalence.
-/

public section
open Silmaril.Languages.Python
open Core.Closure
open Compile.Closure.Body
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.CompilerBoundary

/-- An equality assertion cannot use the local-module alternative with no
candidate module names. This does not reject other assertion profiles. -/
theorem skip_local_module_assertion (scope : Source.Scope) (left right : Source.Expr) :
    LocalModules.check scope [] (.assert_ (.comparison left [(.eq, right)]) none) = none := by
  simp [LocalModules.check, LocalModules.reference_nil]

/-- Method-bearing source must bypass the method-free definition alternative. -/
theorem skip_method_free (scope child : Source.Scope) (name method : String)
    (bases : List Source.Expr) (parameters : List Source.Parameter)
    (body rest : List Source.Stmt) (decorators : List Source.Expr) (returns : Option Source.Expr)
    (keywords : List (Option String × Source.Expr)) :
    ModuleClass.define? scope child name bases
      (.functionDef method parameters body decorators returns :: rest) keywords = none :=
  ModuleClass.define_functionDef scope child name method bases parameters body rest decorators returns keywords

/-- Public guard and operand equations produce an actual Translation certificate
and a compiler-result equation, while retaining the supplied scope/frame identity. -/
theorem lower_attribute_store
    (tree : Source.ScopeTree) (globals : Bool) (index : Nat)
    (ordinaryBody : tree.scope.context.containsYield = false)
    (name field : String) (source : Source.Expr) (rest : List Source.Stmt)
    (ordinaryField : field ≠ "__dict__") (allowed : Class.reserved field = false)
    (value receiver : Compile.Closure.Body.Expr (Compile.Closure.frameLayout tree.scope))
    (valueChecked : mutationOperand? tree.scope globals source = some value)
    (receiverChecked : mutationOperand? tree.scope globals (.name name) = some receiver)
    (tail : {code // Compile.Closure.Body.Translation tree index rest code})
    (tailChecked : lowerBodyWith tree globals index rest = .ok tail) :
    ∃ translated : Compile.Closure.Body.Translation tree index
        (.assignTargets [.attribute (.name name) field] source :: rest)
        (.mutate (.storeAttribute receiver field value) tail.val),
      lowerBodyWith tree globals index
        (.assignTargets [.attribute (.name name) field] source :: rest) = .ok ⟨_, translated⟩ :=
  Silmaril.Proofs.PreparedHooks.CompilerBoundary.lower_attribute_store tree globals index ordinaryBody
    name field source rest ordinaryField allowed value receiver valueChecked receiverChecked tail tailChecked

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.CompilerBoundary

module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs

public section
open Silmaril.Languages.Python
open Core.Closure
open Compile.Closure.Body
namespace Silmaril.Proofs.PreparedHooks.CompilerBoundary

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
        (.assignTargets [.attribute (.name name) field] source :: rest) = .ok ⟨_, translated⟩ := by
  have recognized : mutation? tree.scope globals
      (.assignTargets [.attribute (.name name) field] source) =
        some (.storeAttribute receiver field value) := by
    simp [mutation?, allowed, valueChecked, receiverChecked]
  exact ⟨_, lowerBodyWith_assignAttribute_of_mutation tree globals index ordinaryBody
    name field source rest _ tail recognized tailChecked⟩

end Silmaril.Proofs.PreparedHooks.CompilerBoundary

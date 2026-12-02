module

public import Silmaril.Logic.Milawa.Level11.Defs

/-! Source extra shapes for the generalization and world tactics. The caller
decodes individual terms from the standalone object domain. -/

@[expose] public section

namespace Silmaril.Milawa.Level11

/-- Source term-list and function-symbol-list recognizers stop at a final atom. -/
def decodeConsSpine {α : Type} (decode : Object → Option α) : Object → Option (List α)
  | .cons head tail => return (← decode head) :: (← decodeConsSpine decode tail)
  | _ => some []

def decodeFunctionSymbol : Object → Option String
  | .symbol name => if functionName name then some name else none
  | _ => none

/-- Recognize the exact proper tuples and inspected fields of the six world
methods. Ignored fields impose no restrictions on their objects. -/
def WorldStep.projectExtras (decodeTerm : Object → Option Term) :
    String → Object → Option WorldStep
  | "SIMPLE-CHANGE-WORLD", _ => some .simpleChangeWorld
  | "E/D", .cons (.symbol theory) (.cons _ (.cons _ (.symbol "NIL"))) =>
      some (.enableDisable theory)
  | "CREATE-THEORY", .cons (.symbol theory) (.cons (.symbol copyOf) (.symbol "NIL")) =>
      some (.createTheory theory copyOf)
  | "RESTRICT", .cons (.symbol theory) (.cons (.symbol rule) (.cons args (.symbol "NIL"))) => do
      let restrictions ← decodeConsSpine decodeTerm args
      if restrictions.all Term.syntaxOk then some (.restrict theory rule restrictions) else none
  | "UPDATE-NOEXEC", .cons add (.cons remove (.symbol "NIL")) => do
      return .updateNoexec (← decodeConsSpine decodeFunctionSymbol add)
        (← decodeConsSpine decodeFunctionSymbol remove)
  | "CHEAPEN", .cons (.symbol theory) (.cons _ (.symbol "NIL")) => some (.cheapen theory)
  | _, _ => none

/-- Both generalization tactics use a dotted pair consisting of a term and
a variable symbol. Expression arities are checked by the environment guard. -/
def Tactic.projectGeneralizationExtras (decodeTerm : Object → Option Term)
    (tag : String) (extra : Object) : Option Tactic := do
  let .cons rawExpr (.symbol name) := extra | none
  let expr ← decodeTerm rawExpr
  if !(expr.syntaxOk && variableName name) then none
  else
    match tag with
    | "GENERALIZE-FIRST" => some (.generalizeFirst expr name)
    | "GENERALIZE-ALL" => some (.generalizeAll expr name)
    | _ => none

end Silmaril.Milawa.Level11

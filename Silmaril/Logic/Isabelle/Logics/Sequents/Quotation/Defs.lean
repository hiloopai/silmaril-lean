module

public meta import Lean.Elab.Macro

/-! # The concrete list prefixes of Isabelle/Sequents -/

namespace Silmaril.Logic.Isabelle.Logics.Sequents.Quotation

public meta section

open Lean

/-- Both sequent grammars use a block parser wrapping one formula. Lean's
antiquotation for the block parser represents a sequence variable such as
`$G`. Folding from the right prefixes each block to the untouched tail. -/
def context (type : Term) (form : Syntax → MacroM Term) (blocks : Array Syntax) : MacroM Term := do
  let mut result ← `(([] : List $type))
  for block in blocks.reverse do
    if block.isAntiquot then
      let g : Term := ⟨block.getAntiquotTerm⟩
      result ← `($g ++ $result)
    else
      let p ← form block[0]
      result ← `($p :: $result)
  return result

end
end Silmaril.Logic.Isabelle.Logics.Sequents.Quotation

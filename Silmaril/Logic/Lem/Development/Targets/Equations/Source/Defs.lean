module

public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # The lexical Boolean matrix already selected by a checked Lem claim -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.ClaimBody
open Core

variable {w : World} {ns : Namespace} {e : Surface.ExprNode}

/-- A concrete claim uses the entire source expression. A schema records
the expression remaining after closure, together with its actual binders. -/
def matrix : ClaimBody w ns e → Surface.ExprNode
  | .concrete _ => e
  | .schema _ _ m .. => m

def ctx : (b : ClaimBody w ns e) → Ctx b.params.length b.locals.length
  | .concrete _ => Fin.elim0
  | .schema _ ds .. => ds.ctx

/-- Keep the original lowering and its proof, before moving any globals. -/
def checked : (b : ClaimBody w ns e) → Checked w ns b.params b.locals b.ctx b.matrix .bool
  | .concrete t => t
  | .schema _ _ _ _ t => t

theorem matrix_scope (b : ClaimBody w ns e) :
    (b.params = [] ∧ b.locals = [] ∧ b.matrix = e) ∨
      Closes w ns e b.locals ⟨b.params, b.ctx⟩ b.matrix := by
  cases b with
  | concrete => exact .inl ⟨rfl, rfl, rfl⟩
  | schema _ _ _ h _ => exact .inr h

theorem checked_close (b : ClaimBody w ns e) : b.checked.term.close = b.sentence := by
  cases b <;> rfl

end Silmaril.Logic.Lem.Elaboration.ClaimBody

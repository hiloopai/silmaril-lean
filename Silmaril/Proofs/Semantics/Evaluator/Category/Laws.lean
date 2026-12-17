module

import Silmaril.Semantics.Evaluator.Category.Defs

/-!
# Category laws for arrow structures

## Total arrows (`TotalArrow`)

Left identity, right identity, and associativity hold by definitional
equality on function composition (`Function.comp` is associative and has
`id` as unit, all definitionally in Lean 4).  Proofs are `rfl`.

## Partial arrows (`PartialArrow`)

Left identity (`id.comp f = f`) holds definitionally: `(some s).bind f.fS`
reduces to `f.fS s` by `Option.bind`, and `f.fQ ∘ id` reduces by eta.

Right identity (`f.comp (id e f.flatReason) = f`) requires that the
identity's `flatReason` match `f`'s.  Proof by cases on each `Option`
component: `(f.fS s).bind some` equals `f.fS s` for both `none` and
`some`.

Associativity (`(f.comp g).comp h = f.comp (g.comp h)`) holds because
`Option.bind` is associative: by cases on the outer `Option`, both sides
reduce to the same term.  The `flatReason` of both sides is `h.flatReason`.

## Lax arrows (`LaxArrow`)

Same function-composition structure as `TotalArrow`; all laws are `rfl`.
-/

namespace Silmaril.Semantics.Evaluator.Category.Proofs

variable {Stmt : Type*} {S S' S'' S''' : Type*} {E E' E'' E''' : Type*}
  {Q Q' Q'' Q''' : Type*} {R R' R'' R''' : Type*}
variable {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
  {c : StmtEval Stmt S'' E'' Q'' R''} {d : StmtEval Stmt S''' E''' Q''' R'''}

/-! ## Partial arrow right identity -/

theorem partialArrow_comp_id (f : PartialArrow a b) :
    f.comp (PartialArrow.id b f.flatReason) = f := by
  ext
  · funext s; cases f.fS s <;> rfl
  · funext e; cases f.fE e <;> rfl
  · rfl
  · funext r; cases f.fR r <;> rfl
  · rfl

/-! ## Partial arrow associativity -/

theorem partialArrow_comp_assoc (f : PartialArrow a b) (g : PartialArrow b c)
    (h : PartialArrow c d) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext
  · funext s; cases f.fS s <;> rfl
  · funext e; cases f.fE e <;> rfl
  · rfl
  · funext r; cases f.fR r <;> rfl
  · rfl

end Silmaril.Semantics.Evaluator.Category.Proofs

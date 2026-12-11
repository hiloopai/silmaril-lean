module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Preservation

/-! # Opening a numeric declaration at its written operand -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Elaboration (Namespace Frame annotate curry bindingRhs)
open Surface (ExprNode)
variable {F : Core.Fragment} {s : Signature} {ls : Locals s} {a k : s.params.Ty}
  {ns : Namespace} {raw e : ExprNode}

/-- Opening reverses only the annotation and parameter wrappers of
`bindingRhs`. The initializer or match inside the body remains intact. -/
inductive Outer (raw : ExprNode) : ExprNode → Prop where
  | raw : Outer raw raw
  | ann {x t} : Outer raw x.val → Outer raw (.typed x t)
  | param {p ps x} : Outer raw (curry ps x).val → Outer raw (.lambda (p :: ps) x)

theorem Outer.annotated {x : Surface.Expr} (h : Outer raw x.val) (ann : Option Surface.Ty) :
    Outer raw (annotate ann x).val := by
  cases ann with | none => exact h | some _ => exact .ann h

theorem Outer.curried {x : Surface.Expr} (h : Outer raw x.val) (ps : List Surface.Pattern) :
    Outer raw (curry ps x).val := by
  induction ps with | nil => exact h | cons p ps ih => exact .param ih

structure OpenTerm (F : Core.Fragment) (s : Signature) where
  locals : Locals s
  type : s.params.Ty
  term : Expr F s.scheme.ranges (ctx locals) type

/-- An exact decomposition. Conversions preserve the erased type
throughout the domain. Users and captures extend the existing context,
which may already contain the lexical dictionaries. -/
inductive Shell (ns : Namespace) (raw : ExprNode) (u : OpenTerm F s) :
    (ls : Locals s) → ExprNode → {a : s.params.Ty} → Expr F s.scheme.ranges (ctx ls) a → Prop where
  | raw : Shell ns raw u u.locals raw u.term
  | typed {ls x t a v} : TypeIn ns s.params t.val a → Shell ns raw u ls x.val (a := a) v →
      Shell ns raw u ls (.typed x t) v
  | convert {ls e a b v same} : Shell ns raw u ls e (a := a) v →
      Shell ns raw u ls e (a := b) (.convert v same)
  | lam {ls p rest x e a b v} : Linear ns (p :: rest) → DomainIn ns s.params p x a →
      Shell ns raw u ((x, a) :: ls) (curry rest e).val (a := b) v →
      Shell ns raw u ls (.lambda (p :: rest) e) (.lam v)
  | capture {ls p rest e a b} {c : Capture s a} {v} : Linear ns (p :: rest) → Captures ns s p c →
      Shell ns raw u (c.scope ls) (curry rest e).val (a := b) v →
      Shell ns raw u ls (.lambda (p :: rest) e) (c.lambda ls v)

end Silmaril.Logic.Lem.Numeric.Source.Whole

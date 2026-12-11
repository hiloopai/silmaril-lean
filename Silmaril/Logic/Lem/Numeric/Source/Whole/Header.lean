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

/-- A source-only typing of the wrappers around a written operand.
Its opening records the symbolic context and result of the operand,
including any initial lexical dictionaries. -/
inductive Header (ns : Namespace) (raw : ExprNode) (inside : Locals s) (result : s.params.Ty) :
    Locals s → ExprNode → s.params.Ty → Type where
  | raw : Header ns raw inside result inside raw result
  | typed {ls x t a} : TypeIn ns s.params t.val a → Header ns raw inside result ls x.val a →
      Header ns raw inside result ls (.typed x t) a
  | convert {ls e a b} : (∀ ν, Satisfies s.scheme.ranges ν → a.erase ν = b.erase ν) →
      Header ns raw inside result ls e a → Header ns raw inside result ls e b
  | lam {ls p rest x e a b} : Linear ns (p :: rest) → DomainIn ns s.params p x a →
      Header ns raw inside result ((x, a) :: ls) (curry rest e).val b →
      Header ns raw inside result ls (.lambda (p :: rest) e) (.arr a b)
  | capture {ls p rest e a b} (c : Capture s a) : Linear ns (p :: rest) → Captures ns s p c →
      Header ns raw inside result (c.scope ls) (curry rest e).val b →
      Header ns raw inside result ls (.lambda (p :: rest) e) (.arr a b)

variable {T : Core.TypeModel} {inside : Locals s} {result : s.params.Ty}

/-- Abstract over the original parameters, projecting vector captures
positionally and transporting only along proved equalities of types. -/
def Header.close (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν)
    (δ : Core.TyEnv s.params.types.length) (body : Capture.Values T ν δ inside → Capture.Value T ν δ result) :
    {ls : Locals s} → {e : ExprNode} → {a : s.params.Ty} → Header ns raw inside result ls e a →
      Capture.Values T ν δ ls → Capture.Value T ν δ a
  | _, _, _, .raw, ρ => body ρ
  | _, _, _, .typed _ h, ρ => h.close ν ok δ body ρ
  | _, _, _, .convert same h, ρ => Eq.ndrec (motive := @Core.Val _ (Vector.types T) δ) (h.close ν ok δ body ρ) (same ν ok)
  | _, _, _, .lam _ _ h, ρ => letI := Vector.types T; fun x => h.close ν ok δ body (ρ.push x)
  | ls, _, _, .capture c _ _ h, ρ => fun x => h.close ν ok δ body (c.extend ν ok δ x ls ρ)

def Header.Agrees {u : OpenTerm F s} (h : Header ns raw u.locals u.type ls e a)
    (t : Expr F s.scheme.ranges (ctx ls) a) : Prop :=
  ∀ (T : Core.TypeModel) (M : @Core.Model (Vector.types T) F) ν ok δ ρ,
    h.close ν ok δ (fun τ => u.term.eval M ν ok δ τ) ρ = t.eval M ν ok δ ρ

end Silmaril.Logic.Lem.Numeric.Source.Whole

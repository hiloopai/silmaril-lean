module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Defs

/-! # Lowering syntax with independently supplied extension clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression
open Core Elaboration

variable {ps : List String} {w : World} {ns : Namespace} {X : Forms ps}

abbrev Site.Code (F : Fragment) (q : Site ps) := Term F q.ctx q.type

def Tree.emit (code : Handler X (Site.Code w.frag))
    {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree w.lookup ns ps X ls Γ e a → Term w.frag Γ a
  | .form op cs => code op (fun i => (cs i).emit code)
  | .var (i := i) .. => .var i
  | .global r .. => .global r
  | .bool (b := b) => .bool b
  | .paren t | .block t | .typed _ t | .binop t | .cons t => t.emit code
  | .app f x => .app (f.emit code) (x.emit code)
  | .lam _ _ b => .lam (b.emit code)
  | .letIn _ x b => .letIn (x.emit code) (b.emit code)
  | .ite c t f => .app (.app (.app ((Data.cond _).map w.data) (c.emit code)) (t.emit code)) (f.emit code)
  | .pair l r | .tuple l r => .app (.app ((Data.pair _ _).map w.data) (l.emit code)) (r.emit code)
  | .nil => (Lists.nil _).map w.lists
  | .list h ts => .app (.app ((Lists.cons _).map w.lists) (h.emit code)) (ts.emit code)

/-- The extension only needs to justify the requested instances and children. -/
abbrev Condition (X : Forms ps) (F : Fragment) :=
  ∀ {q n} {qs : Fin n → Site ps}, X q qs → (∀ i, (qs i).Code F) → Prop

def Tree.Meets (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag)
    {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree w.lookup ns ps X ls Γ e a → Prop
  | .form op cs => ok op (fun i => (cs i).emit code) ∧ ∀ i, (cs i).Meets code ok
  | .var .. | .global .. | .bool | .nil => True
  | .paren t | .block t | .typed _ t | .binop t | .cons t | .lam _ _ t => t.Meets code ok
  | .app l r | .letIn _ l r | .pair l r | .tuple l r | .list l r => l.Meets code ok ∧ r.Meets code ok
  | .ite c t f => c.Meets code ok ∧ t.Meets code ok ∧ f.Meets code ok

def Site.Lowered (w : World) (ns : Namespace) (q : Site ps) (b : q.Code w.frag) : Prop :=
  Lowers w ns ps q.locals q.ctx q.node q.type b.erase

/-- A local typing rule for an extension. It cannot assume that the
surrounding program has already lowered. -/
def Licensed (w : World) (ns : Namespace) (code : Handler X (Site.Code w.frag))
    (ok : Condition X w.frag) : Prop :=
  ∀ {q n} {qs : Fin n → Site ps} (tag : X q qs) children, ok tag children →
    (∀ i, (qs i).Lowered w ns (children i)) → q.Lowered w ns (code tag children)

/-- A law at a single model and type assignment. Each child is provided
as an open function since the extension may choose its local environment. -/
def Realizes [TypeModel] {F : Fragment} (M : Model F) (δ : TyEnv ps.length)
    (code : Handler X (Site.Code F)) (ok : Condition X F) (meaning : Handler X (Site.Value δ)) : Prop :=
  ∀ {q n} {qs : Fin n → Site ps} (tag : X q qs) children, ok tag children →
    (code tag children).eval M δ = meaning tag (fun i => (children i).eval M δ)

def noForms {A : Site ps → Type} : Handler (ordinary ps) A := fun op _ => nomatch op

end Silmaril.Logic.Lem.Reconstruction.Expression

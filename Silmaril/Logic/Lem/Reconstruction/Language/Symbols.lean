module

public import Silmaril.Logic.Lem.Reconstruction.Language.Common
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

/-! # Supplying the symbols of a chosen intrinsic source expression -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression
open Core Elaboration
variable {F G : Fragment} {ps : List String} {X : Forms ps} {ns : Namespace}

/-- Positive lookups are preserved. Additional identities cannot affect
the already chosen lexical resolution. -/
def Lookup.Preserves (src : Lookup F) (dst : Lookup G) (f : Hom F G) : Prop :=
  ∀ {k c}, src k = some c → dst k = some (c.map f)

/-- Supply symbols without rerunning inference or changing an instance,
a form, a child context or the original located syntax. -/
def Tree.linkSymbols {src : Lookup F} {dst : Lookup G} {f : Hom F G}
    (hmap : src.Preserves dst f)
    {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree src ns ps X ls Γ e a → Tree dst ns ps X ls Γ e a
  | .form op ts => .form op (fun i => (ts i).linkSymbols hmap)
  | .var h i => .var h i
  | .global r h k l => .global (r.map f) h k (hmap l)
  | .bool => .bool
  | .paren t => .paren (t.linkSymbols hmap)
  | .block t => .block (t.linkSymbols hmap)
  | .typed h t => .typed h (t.linkSymbols hmap)
  | .binop t => .binop (t.linkSymbols hmap)
  | .cons t => .cons (t.linkSymbols hmap)
  | .lam h k t => .lam h k (t.linkSymbols hmap)
  | .app x y => .app (x.linkSymbols hmap) (y.linkSymbols hmap)
  | .letIn h x y => .letIn h (x.linkSymbols hmap) (y.linkSymbols hmap)
  | .pair x y => .pair (x.linkSymbols hmap) (y.linkSymbols hmap)
  | .tuple x y => .tuple (x.linkSymbols hmap) (y.linkSymbols hmap)
  | .nil => .nil
  | .list x y => .list (x.linkSymbols hmap) (y.linkSymbols hmap)
  | .ite x y z => .ite (x.linkSymbols hmap) (y.linkSymbols hmap) (z.linkSymbols hmap)

end Silmaril.Logic.Lem.Reconstruction.Expression

module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Defs

/-! # Fill the source holes and reuse the resolved sugar compiler -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning
open Core Pattern Reconstruction.Expression

variable {ps : List String} {n : Nat} {qs : Fin n → Site ps} {l : Locals ps.length}
  {a b : Ty ps.length} {e : Surface.Expr} {es : List Surface.Expr}
  {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {R : Config M ps.length}

abbrev Terms (F : Fragment) (qs : Fin n → Site ps) := ∀ i, (qs i).Code F

def Use.term (u : Use qs l e a) (cs : Terms F qs) : Term F l.ctx a :=
  cast (congrArg (fun c : Adapter.Context _ => Term F c.2 a) (input_context l e a))
    (cast (congrArg (Site.Code F) u.same) (cs u.index))

def Items.terms (cs : Terms F qs) : {es : List Surface.Expr} → Items qs l a es → List (Term F l.ctx a)
  | _, .nil => []
  | _, .cons u rest => u.term cs :: rest.terms cs

def Restriction.domain (cs : Terms F qs) :
    {s : Binder} → {a : Ty ps.length} → {p : Pat M a} → Restriction qs R l s p → Domain M l.ctx a
  | _, _, _, .name Q => .unbounded Q
  | _, _, _, .list u _ => .list (u.term cs)
  | _, _, _, .set Q u _ => .set Q (R.sets.unpack (u.term cs))
  | _, _, _, .finite _ us _ => .finite (us.terms cs)

def Binders.fill (cs : Terms F qs) :
    {l : Locals ps.length} → {seen : List String} → {bs : List Binder} → {a : Ty ps.length} →
    {q : Query a} → Binders qs R l seen bs q → Expr M l a
  | _, _, _, _, _, .test x => .core (x.term cs)
  | _, _, _, _, _, .list x g => .guard (g.term cs) (.list [x.term cs]) (.list [])
  | _, _, _, _, _, .set Q x g => .guard (g.term cs) (.set Q [x.term cs]) (.set Q [])
  | _, _, _, _, _, .quant (p := p) (u := u) d _ xs => .quant u (d.domain cs) p (xs.fill cs)
  | _, _, _, _, _, .collect (p := p) x _ _ xs => .collect (x.term cs) p (xs.fill cs)
  | _, _, _, _, _, .image (p := p) d _ xs => .image (d.domain cs) p (xs.fill cs)

def Actions.fill {m : MonadInfo F} (cs : Terms F qs) :
    {l : Locals ps.length} → {bs : List (Surface.Pattern × Surface.Expr)} →
    Actions qs R m b e l bs → Expr M l (applyT m.t b)
  | _, _, .done x => .core (x.term cs)
  | _, _, .bind (p := p) x _ h xs => .bind (m.op _ b) (x.term cs) p h (xs.fill cs)
  | _, _, .bindCase (p := p) miss x _ _ xs => .bindCase (m.op _ b) (x.term cs) p miss (xs.fill cs)

def Form.fill (cs : Terms F qs) :
    {node : Surface.ExprNode} → {a : Ty ps.length} → Form qs R l node a → Expr M l a
  | _, _, .list us => .list (us.terms cs)
  | _, _, .empty => R.sets.pack (.empty _)
  | _, _, .set Q us => R.sets.pack (.set Q (us.terms cs))
  | _, _, .quant _ xs => xs.fill cs
  | _, _, .collect _ xs => xs.fill cs
  | _, _, .image xs => R.sets.pack (xs.fill cs)
  | _, _, .action _ xs => xs.fill cs

def code (R : Config M ps.length) : Handler (forms R) (Site.Code F) :=
  fun tag cs => Adapter.restore ((Form.fill cs tag).lower R.library)

/-- Resolution and coverage evidence belongs to the tag. No test of
a child's implementation is needed to type or interpret the form. -/
def ready (R : Config M ps.length) : Condition (forms R) F := fun _ _ => True

end Silmaril.Logic.Lem.Sugar.Source.Meaning

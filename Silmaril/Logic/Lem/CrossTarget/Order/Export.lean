module

public import Silmaril.Logic.Lem.CrossTarget.Order.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Interfaces

/-! # Checking an external profile against the public Lem export -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Order
open Core Classes Elaboration

/-- Class inference and ordinary inference store their tuple keys in
different tables. Explicit namespace annotations keep precedence. -/
def shapeContext (w : World) (ctx : Classes.Adapter.Context) :=
  {ctx with inferred := ctx.inferred ++ w.inferred}

/-- An original, publicly addressable constant, before rewriting by
inline directives. Methods are declared separately by their class. -/
structure Export (w : World) (ctx : Classes.Adapter.Context) (ns : Namespace)
    (k : Key) (p : Qualified) (y : TupleShape.Key p.plain.body) where
  visible : ns.Resolves k k
  ordinary : ctx.methods.lookup k = none
  q : Qualified
  recorded : ctx.qualified.lookup k = some q ∨ ctx.qualified.lookup k = none ∧ q.needs = []
  symbol : w.frag.Const q.lower
  installed : w.lookup k = some ⟨_, symbol⟩
  shape : TupleShape.Key q.plain.body
  origin : Classes.Adapter.SchemeAt (shapeContext w ctx) ns k shape
  alignment : Alignment q p
  grouped : shape.val.subst (Ty.param ∘ alignment.params) = y.val

/-- Supply the public namespace and final class context of the link.
No printed signature is used to guide inference. -/
def export? (w : World) (ctx : Classes.Adapter.Context) (ns : Namespace)
    (k : Key) (p : Qualified) (y : TupleShape.Key p.plain.body) : Option (Export w ctx ns k p y) := do
  let resolved ← (ns.resolve default k).toOption
  if hv : resolved.val = k then
    if hm : ctx.methods.lookup k = none then
      let e ← w.lookup k
      let q := (ctx.qualified.lookup k).getD ⟨e.1, []⟩
      have hq : ctx.qualified.lookup k = some q ∨ ctx.qualified.lookup k = none ∧ q.needs = [] := by
        unfold q
        cases ctx.qualified.lookup k <;> simp
      let c ← Classes.Link.qualified? w k q
      let x ← Classes.Adapter.schemeAt (shapeContext w ctx) ns k q.plain
      let a ← grouped? q p x.val y
      return ⟨(congrArg (ns.Resolves k) hv).mp resolved.property, hm, q, hq, c.val, c.property, x.val, x.property, a.val, a.property⟩
    else none
  else none

def Export.body {w ctx ns k p y} (e : Export w ctx ns k p y) : Classes.Body w.frag p.lower :=
  e.alignment.wrapper e.symbol

end Silmaril.Logic.Lem.CrossTarget.Order

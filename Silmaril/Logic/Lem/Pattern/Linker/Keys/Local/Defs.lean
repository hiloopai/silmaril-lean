module

public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Check

/-! # A local function supplied to a grouped argument -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys

open Core Elaboration
variable {w : World} {ns : Namespace} {ps : List String} {a r : Ty ps.length}

/-- Evidence of an actual use, even when the result alone has a unique
grouping. The new name shadows every outer spelling at this site. -/
inductive Supplies (c : Context w ns ps) (x : String) (k : TupleShape.Key a) :
    Surface.ExprNode → Ty ps.length → Prop where
  | argument {f u p b} : Shape.NameAt u.val p → p.root.val = x → p.rest = [] →
      Shape.Grouping w ns ps (x :: c.names) (c.ctx.push a) (c.keys.push a (some k)) f.val (.arr k.val b) →
      Shape.Grouping w ns ps (x :: c.names) (c.ctx.push a) (c.keys.push a (some k)) u.val k.val →
      Supplies c x k (.app f u) b
  | next {f u d b} : Supplies c x k f.val (.arr d b) →
      Shape.Grouping w ns ps (x :: c.names) (c.ctx.push a) (c.keys.push a (some k)) u.val d →
      Supplies c x k (.app f u) b
  | paren {e b} : Supplies c x k e.val b → Supplies c x k (.paren e) b
  | block {e b} : Supplies c x k e.val b → Supplies c x k (.block e) b

variable {c : Context w ns ps} {x : String} {k : TupleShape.Key a} {e : Surface.ExprNode}

theorem Supplies.grouping (h : Supplies c x k e r) :
    Shape.Grouping w ns ps (x :: c.names) (c.ctx.push a) (c.keys.push a (some k)) e r := by
  induction h <;> first
  | exact .app (by assumption) (by assumption)
  | exact .paren (by assumption) | exact .block (by assumption)

/-- Require the proposed key verbatim. A different grouping at the
same Core type cannot justify this premise. -/
def readKey? (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Shape.Locals Γ) (fuel : Nat) (e : Surface.ExprNode) {t : Ty ps.length} (k : TupleShape.Key t) :
    Option (PLift (Shape.Of w ns ps ls Γ δ e k)) := do
  let actual ← Shape.readExpected w ns ps ls Γ δ fuel e t (some k)
  if eq : actual.val = k then return ⟨eq ▸ actual.property⟩ else none

def arrowKey (u : TupleShape.Key a) (v : TupleShape.Key r) : TupleShape.Key (.arr a r) :=
  ⟨.arr u.val v.val, Bool.and_eq_true_iff.mpr ⟨u.property.1, v.property.1⟩,
    congrArg₂ Ty.arr u.property.2 v.property.2⟩

variable (c : Context w ns ps) (x : String) (a : Ty ps.length)

/-- Read trailing operands right to left with the new name masked.
Recheck them with the proposed key. Never search beneath another binder. -/
def Context.supplies? : Nat → (e : Surface.ExprNode) → {b : Ty ps.length} → (out : TupleShape.Key b) →
    Option {k : TupleShape.Key a // Supplies c x k e out.val}
  | 0, _, _, _ => none
  | fuel+1, .paren e, _, out => (Context.supplies? fuel e.val out).map fun v => ⟨v.val, .paren v.property⟩
  | fuel+1, .block e, _, out => (Context.supplies? fuel e.val out).map fun v => ⟨v.val, .block v.property⟩
  | fuel+1, .app f u, _, out => do
    let ls := x :: c.names
    let Γ := c.ctx.push a
    if let some ⟨p, name⟩ := Shape.nameAt u.val then
      if slot : p.root.val = x ∧ p.rest = [] then
        let (wanted, _) ← Shape.arrowProposal w ns ls fuel f.val none (some out.val)
        let k ← Shape.keyAt a wanted
        let δ := c.keys.push a (some k)
        let fn ← readKey? w ns ps ls Γ δ fuel f.val (arrowKey k out)
        let arg ← readKey? w ns ps ls Γ δ fuel u.val k
        return ⟨k, .argument name slot.1 slot.2 fn.down arg.down⟩
    let b ← Shape.headType w ns ps ls Γ fuel u.val <|> parameterHint w ns fuel ls Γ u
    let item ← Shape.readNode w ns ps ls Γ (c.keys.push a none) fuel u.val b
    let v ← Context.supplies? fuel f.val (arrowKey item.val out)
    let actual ← readKey? w ns ps ls Γ (c.keys.push a (some v.val)) fuel u.val item.val
    return ⟨v.val, .next v.property actual.down⟩
  | _, _, _, _ => none

/-- Both sides have to explain the same key. The initializer lives in
the preceding scope and cannot see the newly introduced name. -/
def Context.functionKey? (src body : Surface.Expr) (out : TupleShape.Key r) :
    Option {k : TupleShape.Key a //
      Shape.Of w ns ps c.names c.ctx c.keys src.val k ∧ Supplies c x k body.val out.val} := do
  let fuel := 4 * body.span.stop.offset + 1
  let ⟨k, used⟩ ← c.supplies? x a fuel body.val out
  let actual ← readKey? w ns ps c.names c.ctx c.keys fuel src.val k
  return ⟨k, actual.down, used⟩

end Silmaril.Logic.Lem.Pattern.Linker.Keys

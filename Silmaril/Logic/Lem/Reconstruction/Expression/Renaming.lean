module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
public import Silmaril.Logic.Lem.Indreln.Binders.Thms

/-! # Scope changes that preserve a Lem source expression -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression
open Core Elaboration Indreln.Binders

variable {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- A change of local names and types with a type-preserving map of indices. -/
structure Move {n : Nat} (ls : List String) (Γ : Ctx n ls.length) where
  locals : List String
  ctx : Ctx n locals.length
  ren : Ren Γ ctx

def Move.push (r : Move ls Γ) (x : String) (a : Ty ps.length) : Move (x :: ls) (Γ.push a) :=
  ⟨x :: r.locals, r.ctx.push a, r.ren.push a⟩

def Move.insert {n : Nat} (ls : List String) (Γ : Ctx n ls.length) (x : String) (a : Ty n) : Move ls Γ :=
  ⟨x :: ls, Γ.push a, fun i => ⟨i.succ, rfl⟩⟩

def Site.move (q : Site ps) (r : Move q.locals q.ctx) : Site ps :=
  ⟨r.locals, r.ctx, q.node, q.type⟩

/-- Keep the same nearest local or preserve absence (including the root of a qualified global). -/
def Move.keepsName (r : Move ls Γ) (name : String) : Prop :=
  r.locals.finIdxOf? name = (ls.finIdxOf? name).map (fun i => (r.ren i).val)

variable {F : Fragment} {get : Lookup F} {w : World} {ns : Namespace} {X : Forms ps}

structure FormMove {q : Site ps} {n : Nat} {qs : Fin n → Site ps}
    (op : X q qs) (r : Move q.locals q.ctx) where
  children : (i : Fin n) → Move (qs i).locals (qs i).ctx
  tag : X (q.move r) (fun i => (qs i).move (children i))

/-- A plan only inspects referenced names. An extension describes how to
move each of its premises. This requires no meaning or implementation. -/
def Tree.Plan {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree get ns ps X ls Γ e a → Move ls Γ → Type 1
  | .form op ts, r => Σ f : FormMove op r, ∀ i, (ts i).Plan (f.children i)
  | .var (p := p) .., r | .global (p := p) .., r => ULift (PLift (r.keepsName p.root.val))
  | .bool, _ | .nil, _ => PUnit
  | .paren t, r | .block t, r | .typed _ t, r | .binop t, r | .cons t, r => t.Plan r
  | .lam (x := x) (a := a) _ _ b, r => b.Plan (r.push x a)
  | .letIn (x := x) (a := a) _ u b, r => u.Plan r × b.Plan (r.push x.val a)
  | .app l h, r | .pair l h, r | .tuple l h, r | .list l h, r => l.Plan r × h.Plan r
  | .ite c t f, r => c.Plan r × t.Plan r × f.Plan r

/-- Change the context without changing any source node or type argument. -/
def Tree.move {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    (t : Tree get ns ps X ls Γ e a) → (r : Move ls Γ) → t.Plan r → Tree get ns ps X r.locals r.ctx e a
  | .form _ ts, _, p => .form p.1.tag (fun i => (ts i).move (p.1.children i) (p.2 i))
  | .var (i := i) h found, r, p =>
    (r.ren i).2 ▸ .var h (p.down.down.trans (congrArg _ found))
  | .global ref h res found, _, p => .global ref (p.down.down.trans (congrArg _ h)) res found
  | .bool, _, _ => .bool
  | .nil, _, _ => .nil
  | .paren t, r, p => .paren (t.move r p)
  | .block t, r, p => .block (t.move r p)
  | .typed ann t, r, p => .typed ann (t.move r p)
  | .binop t, r, p => .binop (t.move r p)
  | .cons t, r, p => .cons (t.move r p)
  | .lam d h b, r, p => .lam d h (b.move (r.push _ _) p)
  | .letIn eq u b, r, p => .letIn eq (u.move r p.1) (b.move (r.push _ _) p.2)
  | .app l h, r, p => .app (l.move r p.1) (h.move r p.2)
  | .pair l h, r, p => .pair (l.move r p.1) (h.move r p.2)
  | .tuple l h, r, p => .tuple (l.move r p.1) (h.move r p.2)
  | .list l h, r, p => .list (l.move r p.1) (h.move r p.2)
  | .ite c t f, r, p => .ite (c.move r p.1) (t.move r p.2.1) (f.move r p.2.2)

/-- The names that must retain their lexical meaning in an ordinary
derivation. A new binder can shadow an outer name. Other profiles
use explicit plans at their own extension sites. -/
def Tree.UsesOnly {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree get ns ps X ls Γ e a → (String → Prop) → Prop
  | .form .., _ => False
  | .var (p := p) .., S | .global (p := p) .., S => S p.root.val
  | .bool, _ | .nil, _ => True
  | .paren t, S | .block t, S | .typed _ t, S | .binop t, S | .cons t, S => t.UsesOnly S
  | .lam (x := x) _ _ b, S => b.UsesOnly (fun y => y = x ∨ S y)
  | .letIn (x := x) _ u b, S => u.UsesOnly S ∧ b.UsesOnly (fun y => y = x.val ∨ S y)
  | .app l h, S | .pair l h, S | .tuple l h, S | .list l h, S => l.UsesOnly S ∧ h.UsesOnly S
  | .ite c t f, S => c.UsesOnly S ∧ t.UsesOnly S ∧ f.UsesOnly S

/-- An extension law for this occurrence. Only the immediate children's
emitted terms are arguments. No recursive lowering of the parent is
assumed. -/
def FormMove.Commutes {q : Site ps} {n : Nat} {qs : Fin n → Site ps}
    {op : X q qs} {r : Move q.locals q.ctx} (f : FormMove op r)
    (code : Handler X (Site.Code F)) (ok : Condition X F) (cs : ∀ i, (qs i).Code F) : Prop :=
  let renamed := fun i => rename (f.children i).ren (cs i)
  ok f.tag renamed ∧ code f.tag renamed = rename r.ren (code op cs)

def Tree.Compatible (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag)
    {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    (t : Tree w.lookup ns ps X ls Γ e a) → (r : Move ls Γ) → t.Plan r → Prop
  | .form _ ts, _, p => p.1.Commutes code ok (fun i => (ts i).emit code) ∧
      ∀ i, (ts i).Compatible code ok (p.1.children i) (p.2 i)
  | .var .., _, _ | .global .., _, _ | .bool, _, _ | .nil, _, _ => True
  | .paren t, r, p | .block t, r, p | .typed _ t, r, p | .binop t, r, p | .cons t, r, p =>
    t.Compatible code ok r p
  | .lam _ _ b, r, p => b.Compatible code ok (r.push _ _) p
  | .letIn _ u b, r, p => u.Compatible code ok r p.1 ∧ b.Compatible code ok (r.push _ _) p.2
  | .app l h, r, p | .pair l h, r, p | .tuple l h, r, p | .list l h, r, p =>
    l.Compatible code ok r p.1 ∧ h.Compatible code ok r p.2
  | .ite c t f, r, p => c.Compatible code ok r p.1 ∧ t.Compatible code ok r p.2.1 ∧ f.Compatible code ok r p.2.2

def Move.Keeps (r : Move ls Γ) (S : String → Prop) : Prop := ∀ x, S x → r.keepsName x

end Silmaril.Logic.Lem.Reconstruction.Expression

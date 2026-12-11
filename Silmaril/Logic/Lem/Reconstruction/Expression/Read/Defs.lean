module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Lowering
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Term-guided readers for located source expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read
open Core Elaboration

variable (w : World) (ns : Namespace) {ps : List String} {X : Forms ps}
    (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag)

/-- A reader must account for the exact supplied term and every extension
node it used. Each call may have its own local context. -/
structure Result (ls : List String) (Γ : Ctx ps.length ls.length)
    (e : Surface.ExprNode) {a : Ty ps.length} (t : Term w.frag Γ a) where
  tree : Tree w.lookup ns ps X ls Γ e a
  emits : tree.emit code = t
  meets : tree.Meets code ok

abbrev Reader := ∀ (ls : List String) (Γ : Ctx ps.length ls.length)
    (e : Surface.ExprNode) {a : Ty ps.length} (t : Term w.frag Γ a),
    Option (Result w ns code ok ls Γ e t)

/-- Try one rule with a reader of smaller depth for its children. -/
abbrev Step := Reader w ns code ok → Reader w ns code ok

variable {w ns code ok} {ls : List String} {Γ : Ctx ps.length ls.length}
    {a : Ty ps.length}

def lookup? (w : World) (k : Key) (r : Ref w.frag ps.length) :
    Option (PLift (w.lookup k = some ⟨r.scheme, r.sym⟩)) :=
  match w.lookup k with
  | none => none
  | some ⟨s, x⟩ =>
    if e : s = r.scheme then do
      let ⟨id⟩ ← w.symbolEq _ (e ▸ x) r.sym
      return ⟨by cases e; cases id; rfl⟩
    else none

def ident? (p : Surface.Path) : {a : Ty ps.length} → (t : Term w.frag Γ a) →
    Option (Result w ns code ok ls Γ (.ident p) t)
  | _, .var i => if h : p.rest = [] ∧ ls.finIdxOf? p.root.val = some i then
      some ⟨.var h.1 h.2, rfl, trivial⟩ else none
  | _, .global r => do
      if h : ls.finIdxOf? p.root.val = none then
        let .ok ⟨k, hk⟩ := ns.resolve p.root.span (components p) | none
        let some ⟨hr⟩ := lookup? w k r | none
        return ⟨.global r h hk hr, rfl, trivial⟩
      else none
  | _, _ => none

def basic (fuel : Nat) (go : Reader w ns code ok) : Reader w ns code ok
  | _, _, .ident p, _, t => ident? p t
  | _, _, .lit (.bool b), _, .bool v => if h : b = v then
      some ⟨.bool, congrArg Term.bool h, trivial⟩ else none
  | ls, Γ, .paren e, _, t => do
      let u ← go ls Γ e.val t
      return ⟨.paren u.tree, u.emits, u.meets⟩
  | ls, Γ, .block e, _, t => do
      let u ← go ls Γ e.val t
      return ⟨.block u.tree, u.emits, u.meets⟩
  | ls, Γ, .typed e ty, a, t => do
      let .ok ⟨b, hb⟩ := lowerTypeIn ns ps fuel ty | none
      if h : b = a then
        let u ← go ls Γ e.val t
        return ⟨.typed (h ▸ hb) u.tree, u.emits, u.meets⟩
      else none
  | ls, Γ, .binop l op r, _, t => do
      let u ← go ls Γ (operatorApp l op r) t
      return ⟨.binop u.tree, u.emits, u.meets⟩
  | ls, Γ, .cons l r, _, t => do
      let u ← go ls Γ (operatorApp l ⟨l.span, "::"⟩ r) t
      return ⟨.cons u.tree, u.emits, u.meets⟩
  | ls, Γ, .letIn binding e, _, .app (a := a) (.lam b) t =>
      match h : bindingRhs binding with
      | none => none
      | some (x, rhs) => do
        let v ← go ls Γ rhs.val t
        let u ← go (x.val :: ls) (Γ.push a) e.val b
        return ⟨.letIn h v.tree u.tree,
          congr (congrArg Term.letIn v.emits) u.emits, v.meets, u.meets⟩
  | ls, Γ, .app f x, _, .app u v => do
      let p ← go ls Γ f.val u
      let q ← go ls Γ x.val v
      return ⟨.app p.tree q.tree, congr (congrArg Term.app p.emits) q.emits, p.meets, q.meets⟩
  | ls, Γ, .lambda (p :: rest) e, _, .lam (a := a) b => do
      if h : distinct (p :: rest) then
        let .ok ⟨(x, y), hy⟩ := domainIn ns fuel ps p (some a) | none
        if eq : y = a then
          have ha : DomainIn ns ps p x a := eq ▸ hy
          let u ← go (x :: ls) (Γ.push a) (curry rest e).val b
          return ⟨.lam h ha u.tree, congrArg Term.lam u.emits, u.meets⟩
        else none
      else none
  | _, _, _, _, _ => none

end Silmaril.Logic.Lem.Reconstruction.Expression.Read

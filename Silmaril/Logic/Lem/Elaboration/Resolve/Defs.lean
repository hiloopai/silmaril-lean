module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs
public import Silmaril.Logic.Lem.Inference.Defs

/-! # Scoped source expressions with implicit lambda domains and global instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- Expose registered schemes for proposing types, including those of
reserved globals. Always check the proposal in the original world. -/
def World.signatures (w : World) : World :=
  {frag := w.frag, data := w.data, lists := w.lists, lookup := w.lookup, model := w.model}

/-- The annotation-free part of lowering. This relation fixes every
symbol before solving constraints, including the intrinsic syntax of lists,
pairs and conditionals. Explicit annotations are never discarded. -/
inductive Resolved (w : World) (ns : Namespace) :
    (ls : List String) → Surface.ExprNode → Inference.Expr w.frag ls.length → Prop where
  | var {ls p i} : p.rest = [] → ls.finIdxOf? p.root.val = some i →
      Resolved w ns ls (.ident p) (.var i)
  | global {ls p k s} (c : w.frag.Const s) : ls.finIdxOf? p.root.val = none →
      ns.Resolves (components p) k → w.lookup k = some ⟨s, c⟩ →
      Resolved w ns ls (.ident p) (.global c)
  | bool {ls b} : Resolved w ns ls (.lit (.bool b)) (.bool b)
  | paren {ls e u} : Resolved w ns ls e.val u → Resolved w ns ls (.paren e) u
  | block {ls e u} : Resolved w ns ls e.val u → Resolved w ns ls (.block e) u
  | app {ls f x u v} : Resolved w ns ls f.val u → Resolved w ns ls x.val v →
      Resolved w ns ls (.app f x) (.app u v)
  | binop {ls l op r u} : Resolved w ns ls (operatorApp l op r) u →
      Resolved w ns ls (.binop l op r) u
  | cons {ls h t u} : Resolved w ns ls (operatorApp h ⟨h.span, "::"⟩ t) u →
      Resolved w ns ls (.cons h t) u
  | lam {ls p rest x e u} : distinct (p :: rest) → simple p = some (x, none) →
      ns.constructorAt [x.val] = none → Resolved w ns (x.val :: ls) (curry rest e).val u →
      Resolved w ns ls (.lambda (p :: rest) e) (.lam u)
  | letIn {ls binding x rhs e u v} : bindingRhs binding = some (x, rhs) →
      ns.constructorAt [x.val] = none → Resolved w ns ls rhs.val u →
      Resolved w ns (x.val :: ls) e.val v → Resolved w ns ls (.letIn binding e) (.letIn u v)
  | ite {ls c t f u v z} : Resolved w ns ls c.val u →
      Resolved w ns ls t.val v → Resolved w ns ls f.val z →
      Resolved w ns ls (.ite c t f) (.app (.app (.app (.global (w.data _ .cond)) u) v) z)
  | pair {ls l r u v} : Resolved w ns ls l.val u → Resolved w ns ls r.val v →
      Resolved w ns ls (.tuple [l, r]) (.app (.app (.global (w.data _ .pair)) u) v)
  | tuple {ls l m r xs u v} : Resolved w ns ls l.val u →
      Resolved w ns ls (.tuple (m :: r :: xs)) v →
      Resolved w ns ls (.tuple (l :: m :: r :: xs)) (.app (.app (.global (w.data _ .pair)) u) v)
  | nil {ls} : Resolved w ns ls (.list []) (.global (w.lists _ .nil))
  | list {ls h ts u v} : Resolved w ns ls h.val u → Resolved w ns ls (.list ts) v →
      Resolved w ns ls (.list (h :: ts)) (.app (.app (.global (w.lists _ .cons)) u) v)

/-- A generalized source body keeps the resolved tree, has precisely the
instances of its scheme, and determines the entire elaboration at each type. -/
def Principal (w : World) (ns : Namespace) (e : Surface.ExprNode)
    (s : Scheme) (b : Body w.frag s) : Prop :=
  let u := Inference.forget b.erase
  Resolved w ns [] e u ∧ ∀ (m : Nat) (a : Ty m),
    ((∃ t : Term w.frag Fin.elim0 a, Inference.forget t.erase = u) ↔
      ∃ args, s.body.subst args = a) ∧ Inference.Unambiguous Fin.elim0 u a

end Silmaril.Logic.Lem.Elaboration

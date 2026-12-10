module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs
public import Silmaril.Logic.Lem.Inference.Thms

/-! # Ordinary expressions in relation rules

Only saturated positive calls can mention a member of the current
block. Ordinary expressions must also resolve in the earlier world.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Core Elaboration

/-- A syntactic restriction, independent of worlds, inference and search. -/
inductive Ordinary (names : List String) : Surface.ExprNode → Prop where
  | ident {p} : p.root.val ∉ names → Ordinary names (.ident p)
  | bool {b} : Ordinary names (.lit (.bool b))
  | app {f x} : Ordinary names f.val → Ordinary names x.val → Ordinary names (.app f x)
  | binop {a op b} : Ordinary names (operatorApp a op b) → Ordinary names (.binop a op b)
  | paren {e} : Ordinary names e.val → Ordinary names (.paren e)
  | block {e} : Ordinary names e.val → Ordinary names (.block e)

/-- Evidence for a resolved expression before its types have been inferred. -/
inductive Resolved (w : World) (ns : Namespace) (blocked : List Key) (ls : List String) :
    Surface.ExprNode → Inference.Expr w.frag ls.length → Prop where
  | localVar {p i} : p.rest = [] → ls.finIdxOf? p.root.val = some i →
      Resolved w ns blocked ls (.ident p) (.var i)
  | global {p k s} (c : w.frag.Const s) : ls.finIdxOf? p.root.val = none →
      k ∉ blocked → ns.Resolves (components p) k → w.lookup k = some ⟨s, c⟩ →
      Resolved w ns blocked ls (.ident p) (.global c)
  | bool {b} : Resolved w ns blocked ls (.lit (.bool b)) (.bool b)
  | app {f x u v} : Resolved w ns blocked ls f.val u → Resolved w ns blocked ls x.val v →
      Resolved w ns blocked ls (.app f x) (.app u v)
  | binop {a op b t} : Resolved w ns blocked ls (operatorApp a op b) t → Resolved w ns blocked ls (.binop a op b) t
  | paren {e t} : Resolved w ns blocked ls e.val t → Resolved w ns blocked ls (.paren e) t
  | block {e t} : Resolved w ns blocked ls e.val t → Resolved w ns blocked ls (.block e) t

variable (w : World) (ns : Namespace) (blocked : List Key) (names ps ls : List String)

structure Draft (e : Surface.ExprNode) where
  expr : Inference.Expr w.frag ls.length
  ordinary : Ordinary names e
  resolved : Resolved w ns blocked ls e expr

def resolve : Nat → (e : Surface.Expr) → Check (Draft w ns blocked names ls e.val)
  | 0, e => reject e.span "rule expression depth exhausted"
  | fuel + 1, ⟨span, node⟩ =>
    if w.rules.any (fun r => r.reserved ns node) then reject span "reserved rule expression"
    else match node with
    | .ident p =>
      if ok : p.root.val ∉ names then
        match hl : ls.finIdxOf? p.root.val with
        | some i =>
          if h : p.rest = [] then .ok ⟨.var i, .ident ok, .localVar h hl⟩
          else reject span "field projection on rule variable"
        | none => do
          let ⟨k, hk⟩ ← ns.resolve span (components p)
          if allowed : k ∉ blocked then
            match h : w.lookup k with
            | none => reject span "missing earlier global"
            | some ⟨_, c⟩ => return ⟨.global c, .ident ok, .global c hl allowed hk h⟩
          else reject span "external relation in a generated block"
      else reject span "recursive occurrence inside a guard or argument"
    | .lit (.bool b) => .ok ⟨.bool b, .bool, .bool⟩
    | .app f x => do
      let t ← resolve fuel f
      let u ← resolve fuel x
      return ⟨.app t.expr u.expr, .app t.ordinary u.ordinary, .app t.resolved u.resolved⟩
    | .binop l op r => do
      let t ← resolve fuel ⟨span, operatorApp l op r⟩
      return ⟨t.expr, .binop t.ordinary, .binop t.resolved⟩
    | .paren e => do
      let t ← resolve fuel e
      return ⟨t.expr, .paren t.ordinary, .paren t.resolved⟩
    | .block e => do
      let t ← resolve fuel e
      return ⟨t.expr, .block t.ordinary, .block t.resolved⟩
    | _ => reject span "unsupported rule expression"

def TermLinks (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode)
    {a : Ty ps.length} (t : Term w.frag Γ a) : Prop :=
  Ordinary names e ∧ Resolved w ns blocked ls e (Inference.forget t.erase) ∧
    Lowers w ns ps ls Γ e a t.erase ∧
    Inference.Unambiguous Γ (Inference.forget t.erase) a

end Silmaril.Logic.Lem.Indreln.Source

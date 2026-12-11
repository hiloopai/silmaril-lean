module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs
public import Silmaril.Logic.Lem.Inference.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Search.Defs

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
  | field {x label} : Ordinary names x.val → Ordinary names (.field x label)
  | set {xs} : (∀ x ∈ xs, Ordinary names x.val) → Ordinary names (.set xs)
  | bool {b} : Ordinary names (.lit (.bool b))
  | app {f x} : Ordinary names f.val → Ordinary names x.val → Ordinary names (.app f x)
  | binop {a op b} : Ordinary names (operatorApp a op b) → Ordinary names (.binop a op b)
  | paren {e} : Ordinary names e.val → Ordinary names (.paren e)
  | block {e} : Ordinary names e.val → Ordinary names (.block e)

/-- Positioned value references in the admitted grammar. A field label is
in the record namespace. An infix operator is a value reference. -/
inductive Refers (x : String) : Surface.ExprNode → Prop where
  | ident {p} : p.root.val = x → Refers x (.ident p)
  | field {e label} : Refers x e.val → Refers x (.field e label)
  | set {e xs} : e ∈ xs → Refers x e.val → Refers x (.set xs)
  | fn {f a} : Refers x f.val → Refers x (.app f a)
  | arg {f a} : Refers x a.val → Refers x (.app f a)
  | binop {a op b} : Refers x (operatorApp a op b) → Refers x (.binop a op b)
  | paren {e} : Refers x e.val → Refers x (.paren e)
  | block {e} : Refers x e.val → Refers x (.block e)

/-- Check the original tree before allowing any adapter to rewrite it.
Return whether it contains a display, projection or equality. -/
def checkOrdinary (names ls : List String) :
    Nat → (e : Surface.Expr) → Check { _b : Bool // Ordinary names e.val }
  | 0, e => reject e.span "rule expression depth exhausted"
  | k+1, ⟨span, node⟩ =>
    let go := checkOrdinary names ls k
    match node with
    | .ident p =>
      if h : p.root.val ∉ names then
        .ok ⟨p.root.val == "=" || (!p.rest.isEmpty && ls.contains p.root.val), .ident h⟩
      else reject span "recursive occurrence inside a guard or argument"
    | .field e _ => do
      let t ← go e
      return ⟨true, .field t.property⟩
    | .set xs => do
      let ts ← Generation.gather fun i => go (xs.get i)
      return ⟨true, .set (by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
        exact (ts i).property)⟩
    | .lit (.bool _) => .ok ⟨false, .bool⟩
    | .app f a => do
      let t ← go f
      let u ← go a
      return ⟨t.val || u.val, .app t.property u.property⟩
    | .binop l op r => do
      let t ← go ⟨span, operatorApp l op r⟩
      return ⟨t.val, .binop t.property⟩
    | .paren e => do
      let t ← go e
      return ⟨t.val, .paren t.property⟩
    | .block e => do
      let t ← go e
      return ⟨t.val, .block t.property⟩
    | _ => reject span "unsupported rule expression"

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

/-- The adapter alternative is confined to predicate-only groups. Both
routes lower the unchanged source under the same ordered binder telescope. -/
def ExpressionLinks (plain : Bool) (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode)
    {a : Ty ps.length} (t : Term w.frag Γ a) : Prop :=
  Ordinary names e ∧ Lowers w ns ps ls Γ e a t.erase ∧
    (TermLinks w ns blocked names ps ls Γ e t ∨ (plain = true ∧ blocked = []))

end Silmaril.Logic.Lem.Indreln.Source

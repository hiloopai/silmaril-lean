module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs
public import Silmaril.Logic.Lem.Inference.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Expression.Tree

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
  | ite {cond yes no} : (∀ e ∈ [cond, yes, no], Ordinary names e.val) →
      Ordinary names (.ite cond yes no)
  | record {base fs} : (∀ e ∈ Tree.record base fs, Ordinary names e.val) →
      Ordinary names (.record base fs)
  | letIn {binding body} : (∀ e ∈ [binding.body, body], Ordinary names e.val) →
      Ordinary names (.letIn binding body)
  | cases {scrutinee arms} : (∀ e ∈ Tree.cases scrutinee arms, Ordinary names e.val) →
      Ordinary names (.cases (some scrutinee) arms)
  | comprehension {elem bs pred} : (∀ e ∈ Tree.comprehension elem bs pred, Ordinary names e.val) →
      Ordinary names (.comprehension false elem bs pred)
  | bool {b} : Ordinary names (.lit (.bool b))
  | num {s n} : Ordinary names (.lit (.num s n))
  | str {s x} : Ordinary names (.lit (.str s x))
  | lambda {ps e} : Ordinary names e.val → Ordinary names (.lambda ps e)
  | quant {b x e} : Ordinary names e.val → Ordinary names (.quant b [.name x] e)
  | app {f x} : Ordinary names f.val → Ordinary names x.val → Ordinary names (.app f x)
  | binop {a op b} : Ordinary names (operatorApp a op b) → Ordinary names (.binop a op b)
  | cons {a b} : Ordinary names (operatorApp a ⟨a.span, "::"⟩ b) → Ordinary names (.cons a b)
  | nil : Ordinary names (.list [])
  | list {h xs} : Ordinary names h.val → Ordinary names (.list xs) → Ordinary names (.list (h :: xs))
  | pair {l r} : Ordinary names l.val → Ordinary names r.val → Ordinary names (.tuple [l, r])
  | tuple {l m r xs} : Ordinary names l.val → Ordinary names (.tuple (m :: r :: xs)) →
      Ordinary names (.tuple (l :: m :: r :: xs))
  | paren {e} : Ordinary names e.val → Ordinary names (.paren e)
  | block {e} : Ordinary names e.val → Ordinary names (.block e)

/-- Positioned value references in the admitted grammar. A field label is
in the record namespace. An infix operator is a value reference. -/
inductive Refers (x : String) : Surface.ExprNode → Prop where
  | ident {p} : p.root.val = x → Refers x (.ident p)
  | field {e label} : Refers x e.val → Refers x (.field e label)
  | set {e xs} : e ∈ xs → Refers x e.val → Refers x (.set xs)
  | lambda {ps e} : Refers x e.val → Refers x (.lambda ps e)
  | quant {b y e} : Refers x e.val → Refers x (.quant b [.name y] e)
  | ite {e cond yes no} : e ∈ [cond, yes, no] → Refers x e.val →
      Refers x (.ite cond yes no)
  | record {e base fs} : e ∈ Tree.record base fs → Refers x e.val →
      Refers x (.record base fs)
  | letIn {e binding body} : e ∈ [binding.body, body] → Refers x e.val →
      Refers x (.letIn binding body)
  | cases {e scrutinee arms} : e ∈ Tree.cases scrutinee arms → Refers x e.val →
      Refers x (.cases (some scrutinee) arms)
  | comprehension {e elem bs pred} : e ∈ Tree.comprehension elem bs pred → Refers x e.val →
      Refers x (.comprehension false elem bs pred)
  | fn {f a} : Refers x f.val → Refers x (.app f a)
  | arg {f a} : Refers x a.val → Refers x (.app f a)
  | binop {a op b} : Refers x (operatorApp a op b) → Refers x (.binop a op b)
  | cons {a b} : Refers x (operatorApp a ⟨a.span, "::"⟩ b) → Refers x (.cons a b)
  | listHead {h xs} : Refers x h.val → Refers x (.list (h :: xs))
  | listTail {h xs} : Refers x (.list xs) → Refers x (.list (h :: xs))
  | pairLeft {l r} : Refers x l.val → Refers x (.tuple [l, r])
  | pairRight {l r} : Refers x r.val → Refers x (.tuple [l, r])
  | tupleHead {l m r xs} : Refers x l.val → Refers x (.tuple (l :: m :: r :: xs))
  | tupleTail {l m r xs} : Refers x (.tuple (m :: r :: xs)) → Refers x (.tuple (l :: m :: r :: xs))
  | paren {e} : Refers x e.val → Refers x (.paren e)
  | block {e} : Refers x e.val → Refers x (.block e)

mutual

/-- Syntax requiring the expression policies, including locally reserved identifiers.
An imported path alone does not enable the adapted route. -/
def hasAdapterForm (ls : List String) (reserved : Surface.ExprNode → Bool) : Surface.ExprNode → Bool
  | .set _ | .field .. | .lit (.num ..) | .lit (.str ..) | .lambda .. | .quant .. => true
  | .ite .. | .record .. | .letIn .. | .cases (some _) _ | .comprehension false .. => true
  | .ident p => reserved (.ident p) || p.root.val == "=" || (!p.rest.isEmpty && ls.contains p.root.val)
  | .app ⟨_, f⟩ ⟨_, x⟩ | .cons ⟨_, f⟩ ⟨_, x⟩ => hasAdapterForm ls reserved f || hasAdapterForm ls reserved x
  | .binop ⟨_, l⟩ op ⟨_, r⟩ => reserved (.ident ⟨op, []⟩) || op.val == "=" || hasAdapterForm ls reserved l || hasAdapterForm ls reserved r
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => hasAdapterForm ls reserved e
  | .list xs | .tuple xs => hasAdapterForms ls reserved xs
  | _ => false

def hasAdapterForms (ls : List String) (reserved : Surface.ExprNode → Bool) : List Surface.Expr → Bool
  | [] => false
  | ⟨_, e⟩ :: es => hasAdapterForm ls reserved e || hasAdapterForms ls reserved es

end

def adapted (w : World) (ns : Namespace) (ls : List String) (e : Surface.ExprNode) : Bool :=
  let reserved := fun x => w.rules.any fun r => r.reserved ns x
  reserved e || hasAdapterForm ls reserved e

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
  | cons {h t u} : Resolved w ns blocked ls (operatorApp h ⟨h.span, "::"⟩ t) u →
      Resolved w ns blocked ls (.cons h t) u
  | pair {l r u v} : Resolved w ns blocked ls l.val u → Resolved w ns blocked ls r.val v →
      Resolved w ns blocked ls (.tuple [l, r]) (.app (.app (.global (w.data _ .pair)) u) v)
  | tuple {l m r xs u v} : Resolved w ns blocked ls l.val u →
      Resolved w ns blocked ls (.tuple (m :: r :: xs)) v →
      Resolved w ns blocked ls (.tuple (l :: m :: r :: xs)) (.app (.app (.global (w.data _ .pair)) u) v)
  | nil : Resolved w ns blocked ls (.list []) (.global (w.lists _ .nil))
  | list {h ts u v} : Resolved w ns blocked ls h.val u → Resolved w ns blocked ls (.list ts) v →
      Resolved w ns blocked ls (.list (h :: ts)) (.app (.app (.global (w.lists _ .cons)) u) v)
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
    | .cons a b => do
      let t ← resolve fuel ⟨span, operatorApp a ⟨a.span, "::"⟩ b⟩
      return ⟨t.expr, .cons t.ordinary, .cons t.resolved⟩
    | .list [] => .ok ⟨.global (w.lists _ .nil), .nil, .nil⟩
    | .list (h :: xs) => do
      let t ← resolve fuel h
      let u ← resolve fuel ⟨span, .list xs⟩
      return ⟨_, .list t.ordinary u.ordinary, .list t.resolved u.resolved⟩
    | .tuple [a, b] => do
      let t ← resolve fuel a
      let u ← resolve fuel b
      return ⟨_, .pair t.ordinary u.ordinary, .pair t.resolved u.resolved⟩
    | .tuple (a :: b :: c :: xs) => do
      let t ← resolve fuel a
      let u ← resolve fuel ⟨span, .tuple (b :: c :: xs)⟩
      return ⟨_, .tuple t.ordinary u.ordinary, .tuple t.resolved u.resolved⟩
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

/-- The adapter alternative excludes groups requesting search. Both
routes lower the unchanged source under the same ordered binder telescope. -/
def ExpressionLinks (noModes : Bool) (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode)
    {a : Ty ps.length} (t : Term w.frag Γ a) : Prop :=
  Ordinary names e ∧ Lowers w ns ps ls Γ e a t.erase ∧
    (TermLinks w ns blocked names ps ls Γ e t ∨ (noModes = true ∧ blocked = [] ∧ adapted w ns ls e = true))

end Silmaril.Logic.Lem.Indreln.Source

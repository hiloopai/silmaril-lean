module

public import Silmaril.Logic.Lem.Elaboration.Signature.Partial

/-! # Declarative lowering from Lem expressions to scoped, linked core terms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- The pattern fragment binds one variable, possibly with an explicit domain.
A whole `_` in that position requests inference independently at each binder. -/
def simple : Surface.Pattern → Option (Surface.Name × Option Surface.Ty)
  | ⟨_, .app ⟨x, []⟩ []⟩ | ⟨_, .paren ⟨_, .app ⟨x, []⟩ []⟩⟩ => some (x, none)
  | ⟨_, .typed ⟨_, .app ⟨x, []⟩ []⟩ ⟨_, .wild⟩⟩ => some (x, none)
  | ⟨_, .typed ⟨_, .app ⟨x, []⟩ []⟩ t⟩ => some (x, some t)
  | _ => none

def distinct (ps : List Surface.Pattern) : Prop :=
  (ps.filterMap fun p => (simple p).map (·.1.val)).Nodup

instance (ps : List Surface.Pattern) : Decidable (distinct ps) := inferInstanceAs (Decidable (List.Nodup _))

def annotate (t : Option Surface.Ty) (e : Surface.Expr) : Surface.Expr :=
  match t with
  | none => e
  | some a => ⟨e.span, .typed e a⟩

def curry (ps : List Surface.Pattern) (e : Surface.Expr) : Surface.Expr :=
  if ps.isEmpty then e else ⟨e.span, .lambda ps e⟩

/-- A function result annotation applies *inside* its parameter binders. -/
def bindingRhs (b : Surface.Binding Surface.Expr) : Option (Surface.Name × Surface.Expr) := do
  let rhs := annotate b.annotation b.body
  match b.head with
  | .value p =>
    let (x, t) ← simple p
    return (x, annotate t rhs)
  | .function x ps => return (x, curry ps rhs)

/-- Reject direct source tuple clashes before erasing arity into binary
products. This guard compares visible syntax. It never unfolds a type
alias, guesses a type for a variable, or bypasses the Core check. -/
def checkTupleShape : Nat → Surface.Ty → Surface.Expr → Check Unit
  | 0, _, e => reject e.span "tuple check depth exhausted"
  | k+1, ty, e =>
    match ty.val, e.val with
    | .paren t, _ => checkTupleShape k t e
    | _, .paren u | _, .block u | _, .typed u _ | _, .letIn _ u => checkTupleShape k ty u
    | _, .ite _ t f => do checkTupleShape k ty t; checkTupleShape k ty f
    | .arrow _ b, .lambda (_ :: rest) body => checkTupleShape k b (curry rest body)
    | .tuple ts, .tuple es => do
      if ts.length != es.length then
        reject e.span s!"tuple arity mismatch, expected {ts.length} components, found {es.length}"
      for (t, u) in ts.zip es do checkTupleShape k t u
    | .app p [t], .list es => do
      if components p == ["list"] then
        for u in es do checkTupleShape k t u
    | _, _ => .ok ()

/-- Use the operator tree already fixed by the source parser. -/
def operatorApp (l : Surface.Expr) (op : Surface.Name) (r : Surface.Expr) : Surface.ExprNode :=
  .app ⟨l.span, .app ⟨op.span, .ident ⟨op, []⟩⟩ l⟩ r

def DomainIn (ns : Namespace) (ps : List String) (p : Surface.Pattern) (x : String) (a : Ty ps.length) : Prop :=
  ∃ n ann, simple p = some (n, ann) ∧ n.val = x ∧
    ∀ t ∈ ann, TypeIn ns ps t.val a ∨ PartialDomain.FitsIn ns ps t a

abbrev Domain := DomainIn (.mk [] [] [])

/-- Rules are independent of search, fuel, and the intrinsic term checker. A
global reference is justified by both scope lookup and its canonical identity. -/
inductive Lowers (w : World) (ns : Namespace) (ps : List String) :
    (ls : List String) → Ctx ps.length ls.length → Surface.ExprNode →
    Ty ps.length → Linked w.frag ps.length ls.length → Prop where
  | adapter {ls Γ e a} (u : World) (f : Extension u w) (r : Rules)
      (b : Term u.frag Γ a) : u.rules = some r → r.expression u.frame ns ps ls Γ e a b →
      Lowers w ns ps ls Γ e a (b.map f.hom).erase
  | step {ls Γ e a} (u : World) (f : Extension u w) (r : Rules)
      (b : Term u.frag Γ a) (children : List (Premise u.frag ps)) :
      u.rules = some r → r.step u.frame ns ps ls Γ e a b children →
      (∀ c ∈ children, Lowers w ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase) →
      Lowers w ns ps ls Γ e a (b.map f.hom).erase
  | var {ls Γ p i} : p.rest = [] → ls.finIdxOf? p.root.val = some i →
      Lowers w ns ps ls Γ (.ident p) (Γ i) (.var i)
  | global {ls Γ p k} (r : Ref w.frag ps.length) : ls.finIdxOf? p.root.val = none →
      ns.Resolves (components p) k → w.lookup k = some ⟨r.scheme, r.sym⟩ →
      Lowers w ns ps ls Γ (.ident p) r.type (.global r)
  | bool {ls Γ b} : Lowers w ns ps ls Γ (.lit (.bool b)) .bool (.bool b)
  | paren {ls Γ e a u} : Lowers w ns ps ls Γ e.val a u → Lowers w ns ps ls Γ (.paren e) a u
  | block {ls Γ e a u} : Lowers w ns ps ls Γ e.val a u → Lowers w ns ps ls Γ (.block e) a u
  | typed {ls Γ e t a u} : TypeIn ns ps t.val a → Lowers w ns ps ls Γ e.val a u →
      Lowers w ns ps ls Γ (.typed e t) a u
  | app {ls Γ e f a b u v} : Lowers w ns ps ls Γ e.val (.arr a b) u →
      Lowers w ns ps ls Γ f.val a v → Lowers w ns ps ls Γ (.app e f) b (.app u v)
  | binop {ls Γ l op r a u} : Lowers w ns ps ls Γ (operatorApp l op r) a u →
      Lowers w ns ps ls Γ (.binop l op r) a u
  | lam {ls Γ p rest x e a b u} : distinct (p :: rest) → DomainIn ns ps p x a →
      Lowers w ns ps (x :: ls) (Γ.push a) (curry rest e).val b u →
      Lowers w ns ps ls Γ (.lambda (p :: rest) e) (.arr a b) (.lam a u)
  | letIn {ls Γ binding x rhs e a b u v} : bindingRhs binding = some (x, rhs) →
      Lowers w ns ps ls Γ rhs.val a u → Lowers w ns ps (x.val :: ls) (Γ.push a) e.val b v →
      Lowers w ns ps ls Γ (.letIn binding e) b (.app (.lam a v) u)
  | ite {ls Γ c t f a u v z} : Lowers w ns ps ls Γ c.val .bool u →
      Lowers w ns ps ls Γ t.val a v → Lowers w ns ps ls Γ f.val a z →
      Lowers w ns ps ls Γ (.ite c t f) a
        (.app (.app (.app ((Data.cond (Γ := Γ) a).map w.data).erase u) v) z)
  | pair {ls Γ l r a b u v} : Lowers w ns ps ls Γ l.val a u → Lowers w ns ps ls Γ r.val b v →
      Lowers w ns ps ls Γ (.tuple [l, r]) (.prod a b)
        (.app (.app ((Data.pair (Γ := Γ) a b).map w.data).erase u) v)
  | tuple {ls Γ l m r xs a b u v} : Lowers w ns ps ls Γ l.val a u →
      Lowers w ns ps ls Γ (.tuple (m :: r :: xs)) b v →
      Lowers w ns ps ls Γ (.tuple (l :: m :: r :: xs)) (.prod a b)
        (.app (.app ((Data.pair (Γ := Γ) a b).map w.data).erase u) v)
  | nil {ls Γ a} : Lowers w ns ps ls Γ (.list []) (.list a)
      ((Lists.nil (Γ := Γ) a).map w.lists).erase
  | cons {ls Γ h t a u} : Lowers w ns ps ls Γ (operatorApp h ⟨h.span, "::"⟩ t) a u →
      Lowers w ns ps ls Γ (.cons h t) a u
  | list {ls Γ h ts a u v} : Lowers w ns ps ls Γ h.val a u →
      Lowers w ns ps ls Γ (.list ts) (.list a) v →
      Lowers w ns ps ls Γ (.list (h :: ts)) (.list a)
        (.app (.app ((Lists.cons (Γ := Γ) a).map w.lists).erase u) v)

structure Checked (w : World) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) (a : Ty ps.length) where
  term : Term w.frag Γ a
  lowers : Lowers w ns ps ls Γ e a term.erase

abbrev Synth (w : World) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) :=
  Σ a, Checked w ns ps ls Γ e a

def DeclPremise.Lowered {w : World} (c : DeclPremise w.frag) : Prop :=
  Lowers w c.scope c.params c.child.locals c.child.ctx c.child.node c.child.type c.child.term.erase

def Checked.declPremise {w ns ps ls Γ e a} (b : Checked w ns ps ls Γ e a) : DeclPremise w.frag :=
  ⟨ns, ps, ls, Γ, e, a, b.term⟩

/-- A declaration can use a direct rule or a rule requiring child
derivations in the preceding world. The policy cannot assume those
derivations for the resulting world or itself establish them. -/
structure CheckedInstallation (w : World) (s : Scope) (d : Surface.Decl) (p : Publication) where
  world : World
  extension : Extension w world
  justified : ∃ r, w.rules = some r ∧
    (r.declaration w.frame s d p world.frame ∨ ∃ cs,
      r.declarationStep w.frame s d p world.frame cs ∧ ∀ c ∈ cs, DeclPremise.Lowered (w := w) c)

def Installation.checked {w s d p} (i : Installation w s d p) : CheckedInstallation w s d p :=
  ⟨i.world, i.extension, by
    obtain ⟨r, h, rule⟩ := i.justified
    exact ⟨r, h, .inl rule⟩⟩

def Installation.step {w v s d p r} (f : Extension w v) (hr : w.rules = some r)
    (cs : List (DeclPremise w.frag)) (rule : r.declarationStep w.frame s d p v.frame cs)
    (children : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c) : CheckedInstallation w s d p :=
  ⟨v, f, r, hr, .inr ⟨cs, rule, children⟩⟩

end Silmaril.Logic.Lem.Elaboration

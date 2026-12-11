module

public import Silmaril.Logic.Lem.Reconstruction.Language.Terms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Reference

/-! # Lexical guards on source bindings and global instantiations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration Expression

/-- Only the spelling is consulted by the pattern resolver. -/
def Variable (g : Store) (ns : Namespace) (ls : List String) (x : String) : Prop :=
  Patterns.Binder ns g.values ls ⟨default, x⟩

/-- Pinned Lem [classifies a function-shaped let](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1691-L1711)
by the visible declaration before checking locals and argument count.
A shadowed or unsaturated constructor application cannot fall back to
a local function. Bare value patterns use the separate variable rule. -/
def Named (g : Store) (ns : Namespace) (ls : List String) (h : Surface.BindingHead) (x : String) : Prop :=
  match h with
  | .value _ => Variable g ns ls x
  | .function name _ => ns.constructorAt [name.val] = none

/-- Ordinary globals admit instantiation. Generated polymorphic functions
and checkers require their original rigid parameters, even through a
module alias. Their internal constructors are unavailable to expressions. -/
def GlobalArgs (ns : Namespace) (ps : List String) (k : Key) {n : Nat}
    (args : Fin n → Ty ps.length) : Prop :=
  match Indreln.Source.Adapter.Polymorphic.atKey k ns with
  | none => True
  | some .constructor => False
  | some (.rigid names) => ∃ e : n = names.length, ∀ i, ∃ j,
      ps.finIdxOf? (names.get (i.cast e)) = some j ∧ args i = .param j

/-- Restrict `Expression.Typed` to lexical binding and permitted global
instances. Constructor patterns use `Patterns.Form`. The proof of scope
travels through the children of *every* extension. -/
inductive Judges (g : Store) (ns : Namespace) (ps : List String) (X : Forms ps) :
    (ls : List String) → Ctx ps.length ls.length → Surface.ExprNode → Ty ps.length → Prop where
  | form {ls Γ e a n} {qs : Fin n → Site ps} : X ⟨ls, Γ, e, a⟩ qs →
      (∀ i, Judges g ns ps X (qs i).locals (qs i).ctx (qs i).node (qs i).type) →
      Judges g ns ps X ls Γ e a
  | var {ls Γ p i} : p.rest = [] → ls.finIdxOf? p.root.val = some i →
      Judges g ns ps X ls Γ (.ident p) (Γ i)
  | global {ls Γ p k s} (args : Fin s.arity → Ty ps.length) : ls.finIdxOf? p.root.val = none →
      ns.Resolves (components p) k → g.known k s → GlobalArgs ns ps k args →
      Judges g ns ps X ls Γ (.ident p) (s.body.subst args)
  | bool {ls Γ b} : Judges g ns ps X ls Γ (.lit (.bool b)) .bool
  | paren {ls Γ e a} : Judges g ns ps X ls Γ e.val a → Judges g ns ps X ls Γ (.paren e) a
  | block {ls Γ e a} : Judges g ns ps X ls Γ e.val a → Judges g ns ps X ls Γ (.block e) a
  | typed {ls Γ e t a} : Annotation.Fits ns ps t a → Judges g ns ps X ls Γ e.val a →
      Judges g ns ps X ls Γ (.typed e t) a
  | app {ls Γ f x a b} : Judges g ns ps X ls Γ f.val (.arr a b) → Judges g ns ps X ls Γ x.val a →
      Judges g ns ps X ls Γ (.app f x) b
  | binop {ls Γ l op r a} : Judges g ns ps X ls Γ (operatorApp l op r) a →
      Judges g ns ps X ls Γ (.binop l op r) a
  | cons {ls Γ h t a} : Judges g ns ps X ls Γ (operatorApp h ⟨h.span, "::"⟩ t) a →
      Judges g ns ps X ls Γ (.cons h t) a
  | lam {ls Γ p rest x e a b} : Variable g ns ls x → distinct (p :: rest) → DomainIn ns ps p x a →
      Judges g ns ps X (x :: ls) (Γ.push a) (curry rest e).val b →
      Judges g ns ps X ls Γ (.lambda (p :: rest) e) (.arr a b)
  | letIn {ls Γ binding x rhs e a b} : Named g ns ls binding.head x.val → bindingRhs binding = some (x, rhs) →
      Judges g ns ps X ls Γ rhs.val a → Judges g ns ps X (x.val :: ls) (Γ.push a) e.val b →
      Judges g ns ps X ls Γ (.letIn binding e) b
  | ite {ls Γ c t f a} : Judges g ns ps X ls Γ c.val .bool → Judges g ns ps X ls Γ t.val a →
      Judges g ns ps X ls Γ f.val a → Judges g ns ps X ls Γ (.ite c t f) a
  | pair {ls Γ l r a b} : Judges g ns ps X ls Γ l.val a → Judges g ns ps X ls Γ r.val b →
      Judges g ns ps X ls Γ (.tuple [l, r]) (.prod a b)
  | tuple {ls Γ l m r xs a b} : Judges g ns ps X ls Γ l.val a →
      Judges g ns ps X ls Γ (.tuple (m :: r :: xs)) b → Judges g ns ps X ls Γ (.tuple (l :: m :: r :: xs)) (.prod a b)
  | nil {ls Γ a} : Judges g ns ps X ls Γ (.list []) (.list a)
  | list {ls Γ h ts a} : Judges g ns ps X ls Γ h.val a → Judges g ns ps X ls Γ (.list ts) (.list a) →
      Judges g ns ps X ls Γ (.list (h :: ts)) (.list a)

variable {g : Store} {ns : Namespace} {ps ls : List String} {X : Forms ps}
    {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

def Scoped {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode}
    {a : Ty ps.length} : Expression.Tree g.lookup ns ps X ls Γ e a → Prop
  | .form _ cs => ∀ i, Scoped (cs i)
  | .var .. | .bool | .nil => True
  | .global (k := k) r _ _ _ => GlobalArgs ns ps k r.args
  | .paren t | .block t | .typed _ t
  | .binop t | .cons t => Scoped t
  | .lam (x := x) _ _ t => Variable g ns ls x ∧ Scoped t
  | .letIn (binding := b) (x := x) _ t u => Named g ns ls b.head x.val ∧ Scoped t ∧ Scoped u
  | .app t u | .pair t u | .tuple t u
  | .list t u => Scoped t ∧ Scoped u
  | .ite t u v => Scoped t ∧ Scoped u ∧ Scoped v

def Demand.Judges (c : Demand) (g : Store) (ns : Namespace) (e : Surface.ExprNode) : Prop :=
  Language.Judges g ns c.params (c.forms g ns) c.locals c.ctx e c.type

abbrev Demand.Term (c : Demand) (g : Store) (ns : Namespace) (e : Surface.ExprNode) :=
  {t : c.Tree g ns e // Scoped t}

variable {d : Surface.Decl}

def Plan.Judges (p : Plan d) (g : Store) (s : Scope) : Prop :=
  ∀ i ν, ((p i).context ν).Judges g s.visible ((Whole.operands d.val).get i).val

abbrev Plan.Terms (p : Plan d) (g : Store) (s : Scope) :=
  ∀ i ν, ((p i).context ν).Term g s.visible ((Whole.operands d.val).get i).val

end Silmaril.Logic.Lem.Reconstruction.Language

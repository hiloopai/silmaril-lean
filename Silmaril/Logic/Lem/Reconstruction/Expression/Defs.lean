module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs

/-! # Typing a located Lem expression before choosing a translation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression
open Core Elaboration

/-- A child may have additional pattern variables, dictionary arguments or
a different result type. A finite index distinguishes repeated children. -/
structure Site (ps : List String) where
  locals : List String
  ctx : Ctx ps.length locals.length
  node : Surface.ExprNode
  type : Ty ps.length

/-- An extension fixes its source form and its ordered premises. Its
typing data need not provide an implementation. -/
abbrev Forms (ps : List String) := Site ps → {n : Nat} → (Fin n → Site ps) → Type 1

def ordinary (ps : List String) : Forms ps := fun _ {_} _ => PEmpty

/-- An extrinsic judgment on raw syntax. Globals require only schemes at
canonical keys. Type arguments are witnesses, including invisible ones.
The type vocabulary here is rank one, with binary products. -/
inductive Typed (known : Key → Scheme → Prop) (ns : Namespace) (ps : List String) (X : Forms ps) :
    (ls : List String) → Ctx ps.length ls.length → Surface.ExprNode → Ty ps.length → Prop where
  | form {ls Γ e a n} {qs : Fin n → Site ps} : X ⟨ls, Γ, e, a⟩ qs →
      (∀ i, Typed known ns ps X (qs i).locals (qs i).ctx (qs i).node (qs i).type) →
      Typed known ns ps X ls Γ e a
  | var {ls Γ p i} : p.rest = [] → ls.finIdxOf? p.root.val = some i →
      Typed known ns ps X ls Γ (.ident p) (Γ i)
  | global {ls Γ p k s} (args : Fin s.arity → Ty ps.length) : ls.finIdxOf? p.root.val = none →
      ns.Resolves (components p) k → known k s →
      Typed known ns ps X ls Γ (.ident p) (s.body.subst args)
  | bool {ls Γ b} : Typed known ns ps X ls Γ (.lit (.bool b)) .bool
  | paren {ls Γ e a} : Typed known ns ps X ls Γ e.val a → Typed known ns ps X ls Γ (.paren e) a
  | block {ls Γ e a} : Typed known ns ps X ls Γ e.val a → Typed known ns ps X ls Γ (.block e) a
  | typed {ls Γ e t a} : Annotation.Fits ns ps t a → Typed known ns ps X ls Γ e.val a →
      Typed known ns ps X ls Γ (.typed e t) a
  | app {ls Γ f x a b} : Typed known ns ps X ls Γ f.val (.arr a b) → Typed known ns ps X ls Γ x.val a →
      Typed known ns ps X ls Γ (.app f x) b
  | binop {ls Γ l op r a} : Typed known ns ps X ls Γ (operatorApp l op r) a →
      Typed known ns ps X ls Γ (.binop l op r) a
  | cons {ls Γ h t a} : Typed known ns ps X ls Γ (operatorApp h ⟨h.span, "::"⟩ t) a →
      Typed known ns ps X ls Γ (.cons h t) a
  | lam {ls Γ p rest x e a b} : distinct (p :: rest) → DomainIn ns ps p x a →
      Typed known ns ps X (x :: ls) (Γ.push a) (curry rest e).val b →
      Typed known ns ps X ls Γ (.lambda (p :: rest) e) (.arr a b)
  | letIn {ls Γ binding x rhs e a b} : bindingRhs binding = some (x, rhs) →
      Typed known ns ps X ls Γ rhs.val a → Typed known ns ps X (x.val :: ls) (Γ.push a) e.val b →
      Typed known ns ps X ls Γ (.letIn binding e) b
  | ite {ls Γ c t f a} : Typed known ns ps X ls Γ c.val .bool → Typed known ns ps X ls Γ t.val a →
      Typed known ns ps X ls Γ f.val a → Typed known ns ps X ls Γ (.ite c t f) a
  | pair {ls Γ l r a b} : Typed known ns ps X ls Γ l.val a → Typed known ns ps X ls Γ r.val b →
      Typed known ns ps X ls Γ (.tuple [l, r]) (.prod a b)
  | tuple {ls Γ l m r xs a b} : Typed known ns ps X ls Γ l.val a →
      Typed known ns ps X ls Γ (.tuple (m :: r :: xs)) b → Typed known ns ps X ls Γ (.tuple (l :: m :: r :: xs)) (.prod a b)
  | nil {ls Γ a} : Typed known ns ps X ls Γ (.list []) (.list a)
  | list {ls Γ h ts a} : Typed known ns ps X ls Γ h.val a → Typed known ns ps X ls Γ (.list ts) (.list a) →
      Typed known ns ps X ls Γ (.list (h :: ts)) (.list a)

abbrev Lookup (F : Fragment) := Key → Option (Entry F)

def registered {F} (get : Lookup F) (k : Key) (s : Scheme) : Prop :=
  (get k).map Sigma.fst = some s

/-- Type-indexed syntax. Each reference retains the symbol and complete
substitution. Source wrappers and original binding heads survive. The
child of an infix node is its application in the parser's grouping. -/
inductive Tree {F : Fragment} (get : Lookup F) (ns : Namespace) (ps : List String) (X : Forms ps) :
    (ls : List String) → Ctx ps.length ls.length → Surface.ExprNode → Ty ps.length → Type 1 where
  | form {ls Γ e a n} {qs : Fin n → Site ps} : X ⟨ls, Γ, e, a⟩ qs →
      (∀ i, Tree get ns ps X (qs i).locals (qs i).ctx (qs i).node (qs i).type) →
      Tree get ns ps X ls Γ e a
  | var {ls Γ p i} : p.rest = [] → ls.finIdxOf? p.root.val = some i →
      Tree get ns ps X ls Γ (.ident p) (Γ i)
  | global {ls Γ p k} (r : Ref F ps.length) : ls.finIdxOf? p.root.val = none →
      ns.Resolves (components p) k → get k = some ⟨r.scheme, r.sym⟩ →
      Tree get ns ps X ls Γ (.ident p) r.type
  | bool {ls Γ b} : Tree get ns ps X ls Γ (.lit (.bool b)) .bool
  | paren {ls Γ e a} : Tree get ns ps X ls Γ e.val a → Tree get ns ps X ls Γ (.paren e) a
  | block {ls Γ e a} : Tree get ns ps X ls Γ e.val a → Tree get ns ps X ls Γ (.block e) a
  | typed {ls Γ e t a} : Annotation.Fits ns ps t a → Tree get ns ps X ls Γ e.val a →
      Tree get ns ps X ls Γ (.typed e t) a
  | app {ls Γ f x a b} : Tree get ns ps X ls Γ f.val (.arr a b) → Tree get ns ps X ls Γ x.val a →
      Tree get ns ps X ls Γ (.app f x) b
  | binop {ls Γ l op r a} : Tree get ns ps X ls Γ (operatorApp l op r) a →
      Tree get ns ps X ls Γ (.binop l op r) a
  | cons {ls Γ h t a} : Tree get ns ps X ls Γ (operatorApp h ⟨h.span, "::"⟩ t) a →
      Tree get ns ps X ls Γ (.cons h t) a
  | lam {ls Γ p rest x e a b} : distinct (p :: rest) → DomainIn ns ps p x a →
      Tree get ns ps X (x :: ls) (Γ.push a) (curry rest e).val b →
      Tree get ns ps X ls Γ (.lambda (p :: rest) e) (.arr a b)
  | letIn {ls Γ binding x rhs e a b} : bindingRhs binding = some (x, rhs) →
      Tree get ns ps X ls Γ rhs.val a → Tree get ns ps X (x.val :: ls) (Γ.push a) e.val b →
      Tree get ns ps X ls Γ (.letIn binding e) b
  | ite {ls Γ c t f a} : Tree get ns ps X ls Γ c.val .bool → Tree get ns ps X ls Γ t.val a →
      Tree get ns ps X ls Γ f.val a → Tree get ns ps X ls Γ (.ite c t f) a
  | pair {ls Γ l r a b} : Tree get ns ps X ls Γ l.val a → Tree get ns ps X ls Γ r.val b →
      Tree get ns ps X ls Γ (.tuple [l, r]) (.prod a b)
  | tuple {ls Γ l m r xs a b} : Tree get ns ps X ls Γ l.val a →
      Tree get ns ps X ls Γ (.tuple (m :: r :: xs)) b → Tree get ns ps X ls Γ (.tuple (l :: m :: r :: xs)) (.prod a b)
  | nil {ls Γ a} : Tree get ns ps X ls Γ (.list []) (.list a)
  | list {ls Γ h ts a} : Tree get ns ps X ls Γ h.val a → Tree get ns ps X ls Γ (.list ts) (.list a) →
      Tree get ns ps X ls Γ (.list (h :: ts)) (.list a)

variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps ls : List String}
    {X : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

/-- Package the original expression, including its outer physical span,
together with its intrinsic derivation. -/
structure Located (get : Lookup F) (ns : Namespace) (ps : List String) (X : Forms ps)
    (ls : List String) (Γ : Ctx ps.length ls.length) (a : Ty ps.length) where
  source : Surface.Expr
  tree : Tree get ns ps X ls Γ source.val a

/-- Interpret the children under arbitrary local assignments. This lets a
form bind variables, select a matching branch or use a child more than once. -/
abbrev Site.Value [TypeModel] (δ : TyEnv ps.length) (q : Site ps) :=
  Env δ q.ctx → Val δ q.type

abbrev Handler (X : Forms ps) (A : Site ps → Type) :=
  ∀ {q n} {qs : Fin n → Site ps}, X q qs → (∀ i, A (qs i)) → A q

/-- Direct value semantics. A handler supplies only the extension forms.
This needs no Core translation or target interpretation. -/
def Tree.denote [TypeModel] (M : Model F) (δ : TyEnv ps.length) (ext : Handler X (Site.Value δ))
    {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree get ns ps X ls Γ e a → Env δ Γ → Val δ a
  | .form op children, ρ => ext op (fun i => (children i).denote M δ ext) ρ
  | .var (i := i) .., ρ => ρ i
  | .global r .., _ => r.eval M δ
  | .bool (b := b), _ => b
  | .paren t, ρ | .block t, ρ | .typed _ t, ρ | .binop t, ρ | .cons t, ρ => t.denote M δ ext ρ
  | .app f x, ρ => f.denote M δ ext ρ (x.denote M δ ext ρ)
  | .lam _ _ b, ρ => fun x => b.denote M δ ext (ρ.push x)
  | .letIn _ x b, ρ => b.denote M δ ext (ρ.push (x.denote M δ ext ρ))
  | .ite c t f, ρ =>
    let flag : Bool := c.denote M δ ext ρ
    if flag then t.denote M δ ext ρ else f.denote M δ ext ρ
  | .pair l r, ρ | .tuple l r, ρ => (l.denote M δ ext ρ, r.denote M δ ext ρ)
  | .nil, _ => []
  | .list h ts, ρ => h.denote M δ ext ρ :: ts.denote M δ ext ρ

end Silmaril.Logic.Lem.Reconstruction.Expression

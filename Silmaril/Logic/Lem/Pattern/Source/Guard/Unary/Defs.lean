module

public import Silmaril.Logic.Lem.Pattern.Source.Lowering

/-! # Local destructuring of a known unary introduction -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Guard.Unary
open Core Linker Elaboration Reconstruction.Expression

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps ls : List String} {l : Locals ps.length} {a b r : Ty ps.length}
  {bind : Surface.Binding Surface.Expr} {rhs : Surface.Expr}

/-- The initializer names a visible unary constructor specialized to the
very introduction relation of the pattern. No proposed lowering occurs here. -/
def Names (R : Resolver M ps.length) (l : Locals ps.length) (path : Surface.Path)
    (make : Closed F (.arr b a)) : Prop :=
  (l.map Prod.fst).finIdxOf? path.root.val = none ∧
  ∃ h v, R.head? path = some h ∧ h.arity = 1 ∧ h.instantiate a = some (.applied 0 b make v)

structure Row (R : Resolver M ps.length) (l : Locals ps.length)
    (bind : Surface.Binding Surface.Expr) (rhs : Surface.Expr) (b a : Ty ps.length) where
  span : Surface.Span
  loc : Surface.Span
  path : Surface.Path
  arg : Surface.Expr
  input : (Pattern.Expression.localBinding R bind).2 = ⟨span, .app ⟨loc, .ident path⟩ arg⟩
  make : Closed F (.arr b a)
  names : Names R l path make
  view : View M (.ctor make)
  pat : Pat M b
  linear : (Pat.via view pat).Linear
  resolved : R.resolve l (Pattern.Expression.localBinding R bind).1 a = .ok ⟨.via view pat, linear⟩
  arities : TupleArity.Consistent (Pattern.Expression.Rows.arities [((Pattern.Expression.localBinding R bind).1, rhs)])

variable {R : Resolver M ps.length} (u : Row R l bind rhs b a)

def Row.arms : Arms R l a [((Pattern.Expression.localBinding R bind).1, rhs)] :=
  ⟨fun _ => .via u.view u.pat, fun _ => u.linear, fun i => by cases Fin.eq_zero i; exact u.resolved,
    u.arities, by simp⟩

abbrev Row.sites (r : Ty ps.length) : Fin 2 → Site ps :=
  Fin.cons (atScope l u.arg b) (u.arms.sites r)

inductive Form (R : Resolver M ps.length) : Forms ps where
  | localLet {ls Γ l bind rhs b a r} (s : SameScope l ls Γ) (u : Row R l bind rhs b a) :
      Form R ⟨ls, Γ, .letIn bind rhs, r⟩ (u.sites r)

def Row.payload (xs : ∀ i, (u.sites r i).Code F) : Term F l.ctx b :=
  (scope l).property.inward (xs 0)

def Row.body (xs : ∀ i, (u.sites r i).Code F) : Term F (u.pat.scope l).ctx r :=
  (scope _).property.inward (xs 1)

def Row.selector (xs : ∀ i, (u.sites r i).Code F) : Term F l.ctx r :=
  u.pat.feed (u.payload xs) (u.pat.close l (u.body xs))

def code : Handler (Form R) (Site.Code F)
  | _, _, _, .localLet s u, xs => s.outward (u.selector xs)

/-- Apply the resolved injection to the interpreted payload, then match
the complete written pattern in the ordinary priority semantics. -/
noncomputable def meaning (δ : TyEnv ps.length) : Handler (Form R) (Site.Value δ)
  | _, _, _, .localLet (r := r) s u, xs, ρ =>
    let env := s.env δ ρ
    let x := u.make.value M δ (xs 0 (toScope (scope _).property δ env))
    u.arms.select δ (fun i => xs i.succ) env x (r.denote δ).point

variable {w : World} {obs : @Observations w.types} {v : @Resolver w.types obs _ w.runtime ps.length}

/-- License only the constructor head and require an irrefutable inner pattern.
The local selector and the two children are never assumed correct. -/
def ready (ns : Namespace) : Condition (Form v) w.frag
  | _, _, _, .localLet (l := l) (b := b) (a := a) _ u, _ =>
    letI := w.types
    letI := obs
    u.pat.irrefutable = true ∧ ∃ fn : Term w.frag l.ctx (.arr b a),
      Justified w ns (child (ps := ps) l ⟨u.loc, .ident u.path⟩ fn) ∧
      ∀ δ ρ, fn.eval w.runtime δ ρ = u.make.value w.runtime δ

end Silmaril.Logic.Lem.Pattern.Source.Guard.Unary

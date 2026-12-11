module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Defs

/-! # Source cases with separate, typed right-hand sides -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Linker Reconstruction.Expression
open Pattern.Expression (Rows packed pack)

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps ls : List String} {Γ : Ctx ps.length ls.length} {l : Locals ps.length}
  {a r : Ty ps.length} {R : Resolver M ps.length} {rows : Rows}

/-- Ordered pattern typing. No body translation or exhaustiveness
assumption is needed to assign a context to every original arm. -/
structure Arms (R : Resolver M ps.length) (l : Locals ps.length) (a : Ty ps.length) (rows : Rows) where
  pat : Fin rows.length → Pat M a
  linear (i) : (pat i).Linear
  resolved (i) : R.resolve l (rows.get i).1 a = .ok ⟨pat i, linear i⟩
  arities : TupleArity.Consistent rows.arities
  nonempty : rows ≠ []

abbrev atScope (l : Locals ps.length) (e : Surface.Expr) (a : Ty ps.length) : Site ps :=
  ⟨l.map Prod.fst, (scope l).val, e.val, a⟩

/-- Re-index the values, preserving the ordering and any shadowed locals. -/
def toScope {n} {l : Locals n} {ls : List String} {Γ : Ctx n ls.length}
    (s : SameScope l ls Γ) (δ : TyEnv n) (ρ : @Env _ _ D δ l.ctx) : Env δ Γ :=
  cast (congrArg (fun ts : Telescope n => Env δ ts.2) s.types) ρ

namespace Arms
variable (A : Arms R l a rows)

abbrev sites (r : Ty ps.length) (i : Fin rows.length) : Site ps :=
  atScope ((A.pat i).scope l) (rows.get i).2 r

def Priority (δ : TyEnv ps.length) (ρ : Env δ l.ctx) (x : Val δ a)
    (i : Fin rows.length) (σ : Env δ ((A.pat i).scope l).ctx) : Prop :=
  (A.pat i).Matches δ x l ρ σ ∧ ∀ j < i, ¬ ∃ τ, (A.pat j).Matches δ x l ρ τ

def Hits (δ : TyEnv ps.length) (ρ : Env δ l.ctx) (x : Val δ a) : Prop :=
  ∃ i σ, (A.pat i).Matches δ x l ρ σ

def Exhaustive : Prop := ∀ δ ρ x, A.Hits δ ρ x

/-- Select the least matching row by its introduction/field relations.
The body is an arbitrary open denotation in that row's lexical scope. -/
noncomputable def select (δ : TyEnv ps.length) (rhs : ∀ i, (A.sites r i).Value δ)
    (ρ : Env δ l.ctx) (x : Val δ a) (miss : Val δ r) : Val δ r :=
  open Classical in
  if h : ∃ i σ, A.Priority δ ρ x i σ then
    rhs h.choose (toScope (scope _).property δ h.choose_spec.choose)
  else miss

end Arms

/-- The input and parameter rules fix the source spans, row order and
packing, including the original binding head of a let or lambda. -/
inductive Form (R : Resolver M ps.length) : Forms ps where
  | input {ls Γ e src rows l a r} (s : SameScope l ls Γ) (h : Input R e src rows) (A : Arms R l a rows) :
      Form R ⟨ls, Γ, e, r⟩ (Fin.cons (atScope l src a) (A.sites r))
  | function {ls Γ e k rows l r} (s : SameScope l ls Γ) (ts : Ctx ps.length (k+1))
      (h : Parameters e (k+1) rows) (A : Arms R l (packed ts) rows) :
      Form R ⟨ls, Γ, e, Ty.arrows ts r⟩ (A.sites r)

noncomputable def meaning (δ : TyEnv ps.length) : Handler (Form R) (Site.Value δ)
  | _, _, _, .input (r := r) s _ A, children, ρ =>
    let env := s.env δ ρ
    let x := children 0 (toScope (scope _).property δ env)
    A.select δ (fun i => children i.succ) env x (r.denote δ).point
  | _, _, _, .function (r := r) s ts _ A, children, ρ =>
    Curried.curry δ ts r fun xs => A.select δ children (s.env δ ρ) (pack δ ts xs) (r.denote δ).point

end Silmaril.Logic.Lem.Pattern.Source

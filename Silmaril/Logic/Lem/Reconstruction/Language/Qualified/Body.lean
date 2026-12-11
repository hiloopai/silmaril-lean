module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Scope
public import Silmaril.Logic.Lem.Reconstruction.Language.PatternMeaning

/-! # Binding heads in a dictionary scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core Elaboration
open Pattern (Locals)
open Pattern.Expression (packed pack params)
open Pattern.Linker (scope)
open Pattern.Source (toScope)

variable {n k : Nat} {D : TypeModel}

abbrev Binding := Surface.Binding Surface.Expr
abbrev Widths := List (String × Nat)

def under (l : Locals n) : {k : Nat} → (Fin k → String) → Ctx n k → Locals n
  | 0, _, _ => l
  | _+1, xs, ts => under ((xs 0, ts 0) :: l) (Fin.tail xs) (Fin.tail ts)

def push {δ : TyEnv n} (l : Locals n) (ρ : @Env _ _ D δ l.ctx) :
    {k : Nat} → (xs : Fin k → String) → (ts : Ctx n k) → Env δ ts → Env δ (under l xs ts).ctx
  | 0, _, _, _ => ρ
  | _+1, xs, ts, vs => push ((xs 0, ts 0) :: l) (ρ.push (vs 0)) (Fin.tail xs) (Fin.tail ts) (Fin.tail vs)

def names (q : Classes.Qualified) (i : Fin q.needs.length) := Classes.Adapter.dictionaryName (q.needs.get i)
def locals (q : Classes.Qualified) := under [] (names q) (q.domains Ty.param)

def domains (q : Numeric.Class.Qualified) (ν : Numeric.Assignment q.plain.params.sizes.length)
    (i : Fin q.needs.length) := (q.needs.get i).dict.erase ν
def sizeNames (q : Numeric.Class.Qualified) (i : Fin q.needs.length) := (q.needs.get i).name
def sizeLocals (q : Numeric.Class.Qualified) (ν : Numeric.Assignment q.plain.params.sizes.length) :=
  under [] (sizeNames q) (domains q ν)

theorem lower_eq (q : Numeric.Class.Qualified) (ν : Numeric.Assignment q.plain.params.sizes.length) :
    q.lower.scheme.body.erase ν = Ty.arrows (domains q ν) (q.plain.scheme.body.erase ν) := by
  obtain ⟨sig, ds⟩ := q; induction ds with
  | nil => rfl
  | cons d _ ih => exact congrArg (Ty.arr (d.dict.erase ν)) (ih ν)

/-- A bare head introduces a value only if it is a variable. For a
function, one packed pattern checks linearity across all parameters.
The return annotation belongs inside those binders. -/
inductive Body (g : Store) (ns : Namespace) (ps : List String) (ws : Widths)
    (l : Locals ps.length) (b : Binding) : String → Ty ps.length → Type where
  | value {p x ann a} : b.head = .value p → simple p = some (x, ann) →
      Patterns.Binder ns g.values [] x →
      (∀ ty ∈ ann, Patterns.Annotation ns ps ws ty a) →
      (∀ ty ∈ b.annotation, Patterns.Annotation ns ps ws ty a) → Body g ns ps ws l b x.val a
  | function {x p qs bound r} (ts : Ctx ps.length (qs.length + 1)) :
      b.head = .function x (p :: qs) → ns.constructorAt [x.val] = none →
      Patterns.Binds ns ps ws (params p qs) (packed ts) bound (l.map Prod.fst) g.values g.ordinary →
      (∀ ty ∈ b.annotation, Patterns.Annotation ns ps ws ty r) → Body g ns ps ws l b x.val (Ty.arrows ts r)

variable {g : Store} {ns : Namespace} {ps : List String} {ws : Widths}
    {b : Binding} {l : Locals ps.length} {x : String} {a : Ty ps.length}

def demand (ps : List String) (ws : Widths) (l : Locals ps.length) (a : Ty ps.length) : Demand :=
  ⟨ps, l.map Prod.fst, (scope l).val, a, ws, false⟩

def Body.demand : {x : String} → {a : Ty ps.length} → Body g ns ps ws l b x a → Demand
  | _, a, .value .. => Qualified.demand ps ws l a
  | _, _, .function (bound := v) (r := r) .. => Qualified.demand ps ws (v ++ l) r

/-- Only inputs which match a refutable parameter constrain the binding.
At a value head the initializer determines the entire value. -/
def Body.Holds {δ : TyEnv ps.length} (obs : @Patterns.Ops D _ δ) (ρ : Env δ l.ctx) :
    {x : String} → {a : Ty ps.length} → (body : Body g ns ps ws l b x a) →
      body.demand.Value (D := D) → Val δ a → Prop
  | _, _, .value .., rhs, v => v = rhs δ (toScope (scope l).property δ ρ)
  | _, _, .function (r := r) ts _ _ pat _, rhs, v =>
    ∀ xs σ, pat.match? obs (pack δ ts xs) l ρ = some σ →
      Curried.uncurry δ ts r v xs = rhs δ (toScope (scope _).property δ σ)

/-- Complete a miss with the carrier's point. The source equation
`Holds` makes no promise about this choice. -/
noncomputable def Body.denote {δ : TyEnv ps.length} (obs : @Patterns.Ops D _ δ) (ρ : Env δ l.ctx) :
    {x : String} → {a : Ty ps.length} → (body : Body g ns ps ws l b x a) →
      body.demand.Value (D := D) → Val δ a
  | _, _, .value .., rhs => rhs δ (toScope (scope l).property δ ρ)
  | _, _, .function (r := r) ts _ _ pat _, rhs =>
    Curried.curry δ ts r fun xs =>
      match pat.match? obs (pack δ ts xs) l ρ with
      | none => (r.denote δ).point
      | some σ => rhs δ (toScope (scope _).property δ σ)

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified

module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Check

/-! # Labeled child callbacks in their original two-binder scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Labels
open Core Elaboration Reconstruction.Expression Pattern.Linker
variable {X : Forms []} {ns : Namespace} {w : World} {I : TypeModel}
  {F : Fragment} {k : Nat} {Γ : Ctx 0 k} {a b r : Ty 0}

/-- The body sees the child, then the label, then the enclosing scope. -/
def childSite (l : Pattern.Locals 0) (e : Surface.Expr) (r : Ty 0) : Reconstruction.Expression.Site [] :=
  ⟨_, (scope l).val, e.val, r⟩

/-- Only the irrefutable binary pattern used by the nominal traversal.
The whole callback body is an independently typed child. -/
inductive Form (ns : Namespace) : Reconstruction.Expression.Site [] →
    {n : Nat} → (Fin n → Reconstruction.Expression.Site []) → Type 1 where
  | pair {ls Γ loc p q e a b r x y} (l : Pattern.Locals 0) (same : SameScope l ls Γ) :
      Traversal.binder ns p = some x → Traversal.binder ns q = some y → y ≠ x →
      Form ns ⟨ls, Γ, .lambda [⟨loc, .tuple [p, q]⟩] e, .arr (.prod a b) r⟩
        (fun _ : Fin 1 => childSite ((y,b) :: (x,a) :: l) e r)

def projections (D : Hom Data.fragment F) (Γ : Ctx 0 k) (a b : Ty 0) :
    Directives.Inline.Sub F ((Γ.push a).push b) (Γ.push (.prod a b)) :=
  Fin.cases (.app ((Data.snd a b).map D) (.var 0))
    (Fin.cases (.app ((Data.fst a b).map D) (.var 0)) (fun i => .var i.succ))

def uncurry (D : Hom Data.fragment F) (body : Term F ((Γ.push a).push b) r) : Term F Γ (.arr (.prod a b) r) :=
  .lam (Directives.Inline.subst (projections D Γ a b) body)

def code (w : World) : Handler (Form ns) (Site.Code w.frag)
  | _, _, _, .pair l h .., cs =>
    h.outward (uncurry (Γ := l.ctx) w.data ((scope _).property.inward (cs 0)))

def toBody {l : Pattern.Locals 0} (δ : TyEnv 0) (ρ : @Env 0 _ I δ l.ctx) : Env δ (scope l).val :=
  cast (congrArg (fun ts : Telescope 0 => Env δ ts.2) (scope l).property.types) ρ

def meaning (δ : TyEnv 0) : Handler (Form ns) (@Site.Value [] I δ)
  | _, _, _, .pair (x := x) (y := y) (a := a) (b := b) l h .., cs =>
    fun ρ pair => cs 0 (toBody (l := (y,b) :: (x,a) :: l) δ (((h.env δ ρ).push pair.1).push pair.2))

/-- The profile must use the same two binders as the source judgment.
Resolution and tuple arity concern only the pattern, never the value
of the body or the result of compiling the callback. -/
def Bound {O : @Pattern.Observations I} {M : @Model I F} (R : @Pattern.Resolver I O F M 0)
    (l : Pattern.Locals 0) (p : Surface.Pattern) (x : String) (a : Ty 0) : Prop :=
  R.resolve l p a = .ok ⟨.bind x, by simp [Pattern.Pat.Linear, Pattern.Pat.scope]⟩

def ok (P : Profile) (w : World) : Condition (Form ns) w.frag
  | _, _, _, .pair (loc := loc) (p := p) (q := q) (e := e) (x := x) (y := y) (a := a) (b := b) l .., _ =>
    ∃ (lib : Imports w.frame) (h : P.Evidence w.frame),
      let R := P.resolver h lib ns []
      Bound R l p x a ∧ Bound R l q y b ∧
        Pattern.TupleArity.Consistent (Pattern.Expression.Rows.arities [(⟨loc, .tuple [p,q]⟩, e)])

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Labels

module

public import Silmaril.Logic.Lem.Pattern.Partial.Thms

/-! # Refutable lambda parameters, independently of explicit matches -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Parameter
open Core Elaboration Linker
open Expression (packed pack)

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n k : Nat} {l : Locals n} {r : Ty n}

/-- Short of coverage, use the same selectors and order of abstraction
as a covered row. Only the unreachable fallback is replaced. -/
def curried (R : Resolver M n) (L : Includes M Lists.model) (ts : Ctx n (k+1))
    (cs : List (Clause M l (packed ts) r)) : Term F l.ctx (Ty.arrows ts r) :=
  let shift := Directives.Inline.shift l.ctx (packed ts)
  let u : Term F (l.ctx.push (packed ts)) (packed ts) := .var 0
  let d := Optional.defaultTerm R.data L R.primitives r
  .app (Expression.currier R.data r ts)
    (.lam (compileWith R.data (fun t => Indreln.Binders.rename shift t) u d cs).value)

/-- The arity is the number of source parameters, never the number of
leaves in a tuple pattern. There is exactly one source RHS. -/
inductive Step (P : Profile) (f : Frame) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) : Surface.ExprNode → (b : Ty ps.length) →
    Term f.frag Γ b → List (Premise f.frag ps) → Prop where
  | lambda (p : Surface.Pattern) (qs : List Surface.Pattern) (rhs : Surface.Expr)
      (lib : Imports f) (ev : P.Evidence f) (l : Locals ps.length) (s : SameScope l ls Γ)
      (ts : Ctx ps.length (qs.length+1)) (r : Ty ps.length)
      (cs : List (@Clause f.types (P.observations ev) _ _ f.runtime l (packed ts) r))
      (u : Term f.frag Γ (Ty.arrows ts r)) :
      Aligned (P.resolver ev lib ns ps) [(Expression.params p qs, rhs)] cs →
      TupleArity.Consistent (Expression.Rows.arities [(Expression.params p qs, rhs)]) →
      (letI := f.types
       ∀ δ ρ xs, Returns δ ρ (pack δ ts xs) cs (r.denote δ).point
         (Curried.uncurry δ ts r ((s.inward u).eval f.runtime δ ρ) xs)) →
      Step P f ns ps ls Γ (.lambda (p :: qs) rhs) _ u (bodies [(Expression.params p qs, rhs)] cs)

def rules (P : Profile) (q : Rules) : Rules :=
  { q with step := fun f ns ps ls Γ e r t cs =>
      q.step f ns ps ls Γ e r t cs ∨ Step P f ns ps ls Γ e r t cs }

def component (P : Profile) (q : Rules) (D : TypeModel) : Component q (rules P q) D :=
  ⟨⟨rfl, by intros; assumption, by intros; assumption, by intros; left; assumption⟩,
    by intros; assumption, .id, ⟨Hom.id _, rfl⟩⟩

end Silmaril.Logic.Lem.Pattern.Partial.Parameter

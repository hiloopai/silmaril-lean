module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Guard
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Expression

/-! # The checked reduction of a unary constructor let -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker
open Core
variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}

theorem SameScope.outward_app {b : Ty ps.length} {ls Γ} (s : SameScope l ls Γ)
    (fn : Term F l.ctx (.arr b a)) (x : Term F l.ctx b) :
    s.outward (.app fn x) = .app (s.outward fn) (s.outward x) :=
  Proofs.outward_app s fn x

/-- A known unary introduction permits using the payload directly when
the inner pattern is irrefutable. -/
theorem unary_hit (R : Resolver M ps.length) {b : Ty ps.length} {make : Closed F (.arr b a)}
    (view : View M (.ctor make)) (pat : Pat M b) (lin : (Pat.via view pat).Linear)
    (body : Term F (pat.scope l).ctx r) (fn : Term F l.ctx (.arr b a)) (y : Term F l.ctx b)
    (law : ∀ δ ρ, fn.eval M δ ρ = make.value M δ) (hit : pat.irrefutable = true)
    (δ : TyEnv ps.length) (ρ : Env δ l.ctx) :
    ((Pat.via view pat).test R.data (.app fn y)).eval M δ ρ = true ∧
      First δ ρ ((Term.app fn y).eval M δ ρ) [⟨.via view pat, lin, body⟩]
        0 ((pat.feed y (pat.close l body)).eval M δ ρ) :=
  Proofs.unary_hit R view pat lin body fn y law hit δ ρ

end Silmaril.Logic.Lem.Pattern.Linker

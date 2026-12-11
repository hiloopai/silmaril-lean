module

public import Silmaril.Logic.Lem.Pattern.Source.Guard.Defs
public import Silmaril.Logic.Lem.Pattern.Source.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Guard

/-! # Direct selectors preserve ordered source meaning and licensing -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Guard
open Core Linker Reconstruction.Expression Elaboration

variable {w : World} {obs : @Observations w.types} {ps : List String} {D : TypeModel}
  (R : @Resolver w.types obs _ w.runtime ps.length)
  (L : @Includes w.types _ _ w.runtime (@Lists.model w.types))

/-- The optimization preserves the direct priority semantics even before
checking permission. The strict proposer separately proves a hit. -/
theorem evaluation (δ : TyEnv ps.length) {q : Site ps} {n} {qs : Fin n → Site ps}
    (tag : Form R q qs) (bs : ∀ i, (qs i).Code w.frag) :
    letI := w.types
    (code R L tag bs).eval w.runtime δ = meaning δ tag (fun i => (bs i).eval w.runtime δ) :=
  (Proofs.eval_eq R L tag bs δ).trans (Source.evaluation L δ tag bs)

theorem eval_outward {F : Fragment} {M : @Model D F} {n} {l : Locals n} {a}
    (δ : TyEnv n) (ρ : Env δ l.ctx) (u : Term F l.ctx a) :
    ((scope l).property.outward u).eval M δ (toScope (scope l).property δ ρ) = u.eval M δ ρ := by
  erw [← (scope l).property.eval_inward, SameScope.in_out]
  simp only [toScope, SameScope.env, cast_cast, cast_eq]

theorem realizesAt (hd : w.types = D) (δ : TyEnv ps.length) :
    Realizes (w.runtimeAt hd) δ (code R L) strict (meaningAt R hd δ) := by
  cases hd
  exact fun tag bs _ => evaluation R L δ tag bs

theorem licensed {ns : Namespace} {P : Profile} {t : Surface.Target} {r : Rules}
    (inc : (rulesWith P t D).Included r) (hr : w.rules = some r)
    (lib : Imports w.frame) (v : P.Evidence w.frame) :
    Licensed w ns (code (P.resolver v lib ns ps) L) strict :=
  Proofs.licensed L inc hr lib v

end Silmaril.Logic.Lem.Pattern.Source.Guard

module

public import Silmaril.Logic.Lem.Directives.Family.Equations.Thms
public import Silmaril.Logic.Lem.Directives.Family.Patterns.Thms
public import Silmaril.Logic.Lem.Directives.Family.Sites
public import Silmaril.Logic.Lem.Development.Targets.Equations.Sites.Thms

/-! # Case functions at their original Lem declaration in a whole target model -/

public section
namespace Silmaril.Logic.Lem.Directives.Family.Checked
open Core
open Reconstruction.Expression (Lookup)
open Silmaril.Inst (Comorphism)
open Development.Target (EquationCompiler)

variable {n d : Nat} {F G : Fragment} {get : Lookup F} {ns : Elaboration.Namespace}
    {p : Surface.Path} {src : Surface.DeclNode} {t : Surface.Target} {Γ : Ctx n d}
    (q : Checked t get ns src) (σ : Fin q.params.length → Ty n) (has : q.casePath = some p)
    (f : Hom F G) {r : Ty n} (x : Term G Γ (q.atTypes σ).carrier)
    (bs : ∀ i, Term G Γ ((q.atTypes σ).branch r i))
    (alt : Layout.Default q.exhaustive (Term G Γ r))

universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}

/-- Compare the lowered call to any candidate of its result type. The
unrestricted sentence quantifies over *all* assignments, even phantom ones. -/
theorem target_iff (E : EquationCompiler c) (X : B.Mod (c.sig G)) (v : Term G Γ r) :
    let N := c.mod G X
    letI := N.types
    let M := N.terms
    (∀ δ, q.Realizes σ (M.reduct f) δ r) →
    ((B.I.obj (c.sig G)).Sat X (E.emit ((q.atTypes σ).call ((q.elim σ has r).map f) x bs alt) v) ↔
      ∀ δ ρ, (q.atTypes σ).Result δ (q.make σ (M.reduct f) δ) (x.eval M δ ρ)
        (fun i => (bs i).eval M δ ρ) (fun h => (alt h).eval M δ ρ) (v.eval M δ ρ)) := by
  intro N M ok
  refine ((E.sat X _ _).trans (Lem.ToHOL.equation_holds_iff _ _ _)).trans ?_
  exact forall_congr' fun δ => forall_congr' fun ρ => q.case_iff σ has f x bs alt M δ ρ (ok δ) _

end Silmaril.Logic.Lem.Directives.Family.Checked

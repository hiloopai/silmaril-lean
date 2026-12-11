module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Defs

/-! # The particular symbol at a numeric family occurrence -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Reconstruction.Expression
open Elaboration (Frame Key Namespace components)
variable {w : Frame} {ns : Namespace} {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}
  {k : Key} {p : Surface.Path} {f : Family w.frag} {d : Nat}
  (free : ls.finIdxOf? p.root.val = none) (name : ns.Resolves (components p) k)
  (found : w.familyAt k = some f)
  (τ : Fin f.arity → Ty ps.length d) (σ : Fin f.lengths → Core.NumExpr d)
  (ν : Assignment d) (ok : Satisfies f.scheme.ranges (fun i => (σ i).eval ν))

/-- Evaluate both substitutions in the caller. No width is inferred
from the specialized result, which may omit every size parameter. -/
def occurrence : Instances (Instances.present w) ns ps
    ⟨ls, Γ, .ident p, (f.scheme.body.erase (fun i => (σ i).eval ν)).subst (fun i => (τ i).erase ν)⟩ Fin.elim0 :=
  .ref (s := f.profile) _ ok (fun i => (τ i).erase ν) free name ⟨f.hom, found⟩

/-- Syntactic identity, even in a model identifying the values of
distinct slots. The inclusion itself need not be injective. -/
theorem occurrence_code :
    Instances.code (occurrence (Γ := Γ) free name found τ σ ν ok) (fun i => i.elim0) =
      .global ⟨_, f.symbol _ ok, fun i => (τ i).erase ν⟩ := by
  simp only [occurrence, Instances.code]
  rw [Instances.inclusion_eq found ⟨f.hom, found⟩]; rfl

theorem occurrence_value {D : Core.TypeModel} (M : Core.Model w.frag)
    (δ : Core.TyEnv ps.length) (ρ : Core.Env δ Γ) :
    Instances.value (Instances.interpretation M) δ (occurrence (Γ := Γ) free name found τ σ ν ok)
        (fun i => i.elim0) ρ =
      (Core.Ref.mk _ (f.symbol _ ok) (fun i => (τ i).erase ν)).eval M δ := by
  exact congrArg (fun t => t.eval M δ ρ) (occurrence_code (Γ := Γ) free name found τ σ ν ok)

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying

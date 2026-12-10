module

public import Silmaril.Logic.Lem.Numeric.Expression.Thms
public import Silmaril.Logic.Lem.Core.ToHOL.Thms

/-! # Numeric Lem expressions in the internal HOL models induced by Core -/

public section
namespace Silmaril.Logic.Lem.Numeric

open Core.ToHOL

variable {T : Core.TypeModel} {F : Core.Fragment} {M : @Core.Model (Vector.types T) F} {k n d : Nat}
  {cs : List (Constraint k)} {Γ : Context n k d} {a : Ty n k}

theorem Expr.hol_eval_iff (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    (e : Expr F cs Γ a) (ν : Assignment k) (ok : Satisfies cs ν)
    (δ : Core.TyEnv n) (ρ : @Core.Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    ∀ (free : @HOL.FreeEnv _ (families F δ)) (y : @HOL.DenoteTy _ (families F δ) (ty F (a.erase ν))),
      @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F (Γ ν)) free (env F δ ρ)
        (term (e.lower D.hom V.hom ν ok).erase) (ty F (a.erase ν)) y ↔
        y = encode F δ (a.erase ν) (e.eval M ν ok δ ρ) := by
  letI := Vector.types T
  intro free y
  rw [eval_iff, Expr.eval_lower]

/-- A certificate for the instance at `ν` transfers to the positional semantics
at `ν`. To conclude validity for all sizes, supply certificates at all admitted sizes. -/
theorem Expr.hol_sound (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    (ps : List (Expr F cs Γ .bool)) (q : Expr F cs Γ .bool)
    (ν : Assignment k) (ok : Satisfies cs ν) (δ : Core.TyEnv n)
    (ρ : @Core.Env _ _ (Vector.types T) δ (Γ ν))
    (proof : letI := Vector.types T
      let premises : List (Core.Term F (Γ ν) .bool) := ps.map fun p => p.lower D.hom V.hom ν ok
      HOL.Proves (ctx F (Γ ν)) (premises.map fun p => term p.erase) (term (q.lower D.hom V.hom ν ok).erase))
    (hp : ∀ p ∈ ps, p.eval M ν ok δ ρ = true) : q.eval M ν ok δ ρ = true := by
  letI := Vector.types T
  exact (q.eval_lower D V ν ok δ ρ).symm.trans (sound proof M δ ρ
    (List.forall_mem_map.mpr fun p h => (p.eval_lower D V ν ok δ ρ).trans (hp p h)))

end Silmaril.Logic.Lem.Numeric

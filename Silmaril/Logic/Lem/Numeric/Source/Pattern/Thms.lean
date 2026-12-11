module

public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Meaning
import Silmaril.Proofs.Logic.Lem.Numeric.Capture

/-! # Captured values in a lowered symbolic body -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Capture

variable {s : Signature} {F : Core.Fragment} {T : Core.TypeModel}
  {M : @Core.Model (Vector.types T) F} {a b : s.params.Ty}
  (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν)
  (δ : Core.TyEnv s.params.types.length)

theorem lambda_eq (p : Capture s a) (ls : Locals s) (ρ : Values T ν δ ls)
    (e : Expr F s.scheme.ranges (ctx (p.scope ls)) b) (x : Value T ν δ a) :
    (p.lambda ls e).eval M ν ok δ ρ x = e.eval M ν ok δ (p.extend ν ok δ x ls ρ) :=
  Proofs.lambda_eq ν ok δ p ls ρ e x

variable (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
  (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))

/-- Covers lambdas, local destructuring and the single total row of a match.
The inherited environment can contain arbitrary class dictionaries. -/
theorem lower_lambda (p : Capture s a) (ls : Locals s) (ρ : Values T ν δ ls)
    (e : Expr F s.scheme.ranges (ctx (p.scope ls)) b) (x : Value T ν δ a) :
    letI := Vector.types T
    ((p.lambda ls e).lower D.hom V.hom ν ok).eval M δ ρ x =
      e.eval M ν ok δ (p.extend ν ok δ x ls ρ) := by
  rw [Expr.eval_lower, lambda_eq]

theorem exists_agree (ls : Locals s) (ρ : Values T ν δ ls) :
    ∃ (l : Pattern.Locals s.params.types.length) (σ : @Core.Env _ _ (Vector.types T) δ l.ctx),
      Agrees ν δ ρ σ :=
  Proofs.exists_agree ν δ ls ρ

variable [@Pattern.Observations (Vector.types T)] (p : Capture s a) (x : Value T ν δ a)
  {ls : Locals s} {l : Pattern.Locals s.params.types.length}
  {ρ : Values T ν δ ls} {σ : @Core.Env _ _ (Vector.types T) δ l.ctx}

/-- The positional environment used by the native function corresponds
binder by binder to the result of matching the specialized pattern. -/
theorem matches_extend (env : Agrees ν δ ρ σ) :
    letI := Vector.types T
    ∃ τ, (p.specialize ν ok V).Matches δ x l σ τ ∧ Agrees ν δ (p.extend ν ok δ x ls ρ) τ :=
  Proofs.matches_extend ν ok δ V p x env

theorem agrees_of_matches (env : Agrees ν δ ρ σ) {τ}
    (hit : letI := Vector.types T; (p.specialize ν ok V).Matches δ x l σ τ) :
    Agrees ν δ (p.extend ν ok δ x ls ρ) τ := by
  letI := Vector.types T
  obtain ⟨_, h, same⟩ := matches_extend ν ok δ V p x env
  exact (Pattern.Pat.matches_unique δ _ x σ h hit) ▸ same

end Silmaril.Logic.Lem.Numeric.Source.Capture

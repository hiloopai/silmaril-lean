module

public import Silmaril.SSA.SSAParameters.Plan.Thms
public import Silmaril.SSA.SSAParameters.Strengthen.Defs
import Silmaril.Proofs.SSA.SSAParameters.Strengthen

/-! Exact syntactic checks and correctness of automatic parameter elimination. -/

public section

namespace SSA.Parameters

variable {S : Sig} {Γ Δ K L N : Ctx S} {A : S.Ty}

theorem gather_iff (f : ∀ ⦃A⦄, Var N A → Option (Rgn S (A :: Γ) K))
    (W : Rgn.LSubst S Γ N K) :
    gather N f = some W ↔ ∀ ⦃A⦄ (x : Var N A), f x = some (W x) :=
  Proofs.gather_iff f W

theorem pull_ren (r : Rgn S Γ K) (ρ : Ren Γ Δ) (κ : Ren K L) (σ : PRen Δ Γ) (μ : PRen L K)
    (hv : PRen.Inv ρ σ) (hl : PRen.Inv κ μ) :
    pull ((r.ren ρ).lren κ) σ μ = some r :=
  Proofs.pull_ren r ρ κ σ μ hv hl

theorem ren_of_pull (r : Rgn S Δ L) (ρ : Ren Γ Δ) (κ : Ren K L) (σ : PRen Δ Γ) (μ : PRen L K)
    (hv : PRen.Sec σ ρ) (hl : PRen.Sec μ κ) (t : Rgn S Γ K) (h : pull r σ μ = some t) :
    (t.ren ρ).lren κ = r :=
  Proofs.ren_of_pull r ρ κ σ μ hv hl t h

/-- Detects absence from the *whole* subtree without a dummy inhabitant of A. -/
theorem drop_iff (b : Rgn S (A :: Γ) K) (r : Rgn S Γ K) :
    drop? b = some r ↔ r.ren Ren.wk = b :=
  Proofs.drop_iff b r

theorem detect_lookup (W : Rgn.LSubst S Γ N K) (x : Var N A) :
    let v := (detect N W).2.lookup x
    ⟨v.1, v.2.2⟩ = select (W x) :=
  Proofs.detect_lookup W x

theorem detect_before (W : Rgn.LSubst S Γ N K) : (detect N W).2.before = W :=
  Proofs.detect_before W

/-- Does not require reachability, acyclicity, or any hypothesis on the signature. -/
theorem eliminate_eqv (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) :
    Rgn.Eqv (eliminate r W) (.wh N r W) := by
  simpa only [eliminate, detect_before] using (detect N W).2.apply_eqv r

end SSA.Parameters

module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExitPacking.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Destructure.Thms

/-! # Singleton coordinates for exactly typed regions -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton

open CategoryTheory

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  (Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop)

/-- Bind branch arguments once, destructure the packed input, and tag the
ordered exits. The result is an arrow of the contextual singleton quotient. -/
def packedBoundArrow {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    ofType Seed (packedInputType Γ) ⟶ ofType Seed (packedExitType L) :=
  ofRegion Seed hr.bindBranchArguments.packInputsDestructure.packExits

end Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton

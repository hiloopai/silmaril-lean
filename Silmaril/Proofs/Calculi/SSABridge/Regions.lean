module

public import Silmaril.Calculi.SSABridge.Image.Thms
public import Silmaril.Calculi.SSABridge.Regions.Defs

/-! Reconstruct λ_iter programs from exactly typed λSSA regions. -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs

open Isotope Isotope.Morphism
open Isotope.SSA.FiniteSum (sumTy)

universe u v

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty} {r : LambdaSSA.Region (Op S)}

theorem region_representable (hr : r.HasType (context Γ).toList [typeCode A]) :
    ∃ a : SSA.Tm S .imp Γ A, LambdaSSA.Region.Obs.{0, u, v} (toRegion a) r := by
  have hs : r.Scoped 1 Γ.length := by simpa using hr.scoped
  obtain ⟨a, ha⟩ := (toIter_image _).2 (SSAIter.encodeSingle_hasType hs hr)
  exact ⟨a, by rw [toRegion, ha]; exact SSAIter.roundTrip_single r hs⟩

theorem exits_representable {k : Nat} (L : Fin k → Silmaril.Ty S.Base)
    (hr : r.HasType (context Γ).toList (List.ofFn L)) :
    ∃ a : SSA.Tm S .imp Γ (sourceType (sumTy L)),
      LambdaSSA.Region.Obs.{0, u, v} (SSAIter.decode k (toIter a)) r := by
  have hs : r.Scoped k Γ.length := by simpa using hr.scoped
  have d := SSAIter.encodeRegion_hasType hs hr
  rw [← typeCode_sourceType (sumTy L)] at d
  obtain ⟨a, ha⟩ := (toIter_image _).2 d
  exact ⟨a, by rw [ha]; exact SSAIter.roundTrip_region r hs⟩

end Silmaril.Calculi.SSABridge.Proofs

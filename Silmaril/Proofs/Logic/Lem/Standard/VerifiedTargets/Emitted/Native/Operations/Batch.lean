module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Claims

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs
open Elaboration

variable {t reg w fs} (b : Build t reg w fs)

theorem obligations_hold
    (ground : ∀ c ∈ b.claims, c.run = true)
    (schemas : ∀ q ∈ b.obligations, q.concrete?.isNone → q.sentence.holds (Development.runtime b.world)) :
    ∀ q ∈ b.obligations, q.sentence.holds (Development.runtime b.world) := by
  rintro ⟨k, kind, src, ns, v, body, e⟩ h
  cases body with
  | schema => exact schemas _ h rfl
  | concrete body =>
    let c : Claim b.world := ⟨k, kind, src, ns, v, body, e⟩
    apply (Development.concrete_iff c).mpr
    apply ground
    rw [b.claims_eq]
    exact List.mem_filterMap.mpr ⟨c.obligation, h, rfl⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs

module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Claims
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Batch

/-! # Exhaustive coverage by named readback checks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Elaboration
variable {t ss F} {d : Standard.Linked t ss} (T : ClaimTable d.development.world F)

/-- Untrusted lookup key. The expression check separately verifies the
full header against the selected job and the emitted module name. -/
def claimKey (path : Key) (xs : Fields) : Key := path ++ [xs[3]?.getD ""]

def ClaimTable.accepts (path : Key) (xs : Fields) : Bool :=
  let k := claimKey path xs
  if h : (d.development.claim? k).isSome then
    (T.observe? (Shallow.namedClaim d.development k h) xs).isSome
  else false

theorem ClaimTable.accepts_observation {path xs} (h : T.accepts (d := d) path xs) :
    ∃ q : Shallow.NamedClaim d.development (claimKey path xs), (T.observe? q xs).isSome := by
  simp only [accepts] at h
  split at h
  · exact ⟨_, h⟩
  · cases h

variable {reg w fs} (b : Build t reg w fs)

/-- With unique qualified keys, first-match lookup covers even the last
claim in the original ordered batch. -/
theorem claims_hold {keys : List Key} (names : b.claims.map Claim.key = keys) (unique : keys.Nodup)
    (proved : ∀ k ∈ keys, ∃ q : Shallow.NamedClaim b k, q.Holds) :
    ∀ c ∈ b.claims, c.run = true := by
  intro c hc
  obtain ⟨q, h⟩ := proved c.key (names ▸ List.mem_map_of_mem hc)
  rw [← List.inj_on_of_nodup_map (names.symm ▸ unique) (List.mem_of_find?_eq_some q.found) hc q.key_eq]; exact h

/-- Combine closed observations with independently proved universally
quantified schemas. No sampling of type assignments is involved. -/
theorem obligations_hold
    (ground : ∀ c ∈ b.claims, c.run = true)
    (schemas : ∀ q ∈ b.obligations, q.concrete?.isNone → q.sentence.holds (Development.runtime b.world)) :
    ∀ q ∈ b.obligations, q.sentence.holds (Development.runtime b.world) :=
  Proofs.obligations_hold b ground schemas

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

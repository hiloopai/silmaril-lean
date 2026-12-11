module

public import Silmaril.Elf.Link.Storeld.Admission.ExampleDefs
public import Silmaril.Elf.Link.Storeld.Admission.Thms
public import Silmaril.Elf.Link.Storeld.Preflight.Example

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Admission.Example

open Silmaril.Formats
open Silmaril.Elf.Link.Storeld.Admission
open Silmaril.Elf.Link.Storeld.Admission.Example
open Silmaril.Elf.Link.Storeld.Example (rootDigest)

theorem kairos_ok (root : Silmaril.Elf.Link.Storeld.Digest) (pinned : root = rootDigest) :
    ∃ kc, Kairos.verify Mtc.sha256Hash kairosStore root kairosWitness = .ok kc := by
  subst pinned
  exact refusal_eq_none.mp (by decide +kernel)

theorem chronos_ok (root : Silmaril.Elf.Link.Storeld.Digest) (pinned : root = rootDigest) :
    ∃ cc, Chronos.verify Mtc.sha256Hash chronosStore now root chronosWitness = .ok cc := by
  subst pinned
  exact refusal_eq_none.mp (by decide +kernel)

/-- The preflight certificate comes from `Preflight.Example.accepted`; only the two small logs
are evaluated here. -/
theorem accepted :
    ∃ cert, admit kairosStore kairosWitness chronosStore now chronosWitness = .ok cert ∧
      cert.preflight.rootDigest = rootDigest := by
  obtain ⟨pc, preflight⟩ := Silmaril.Elf.Link.Storeld.Preflight.Example.accepted
  obtain ⟨kc, kairos⟩ := kairos_ok pc.rootDigest (rootDigest_of_pin pc)
  obtain ⟨cc, chronos⟩ := chronos_ok pc.rootDigest (rootDigest_of_pin pc)
  exact ⟨_, check_of preflight kairos chronos, rootDigest_of_pin pc⟩

theorem coalesced :
    kairosStore.coalesce Mtc.sha256Hash 0 kairosCoalesced coalesceProof =
      some (kairosStoreCoalesced, 1) := by
  decide +kernel

theorem coalesced_accepted :
    ∃ cert, admit kairosStoreCoalesced (kairosWitness.coalesce 1 coalesceProof) chronosStore now
      chronosWitness = .ok cert := by
  obtain ⟨cert, admitted, -⟩ := accepted
  exact kairos_coalesce_preserves_admission admitted rfl coalesced

theorem retired :
    admit (kairosStore.retire 3) kairosWitness chronosStore now chronosWitness =
        .error (.kairos (.retiredEpoch 3)) ∧
      ∃ cc, Chronos.verify Mtc.sha256Hash chronosStore now rootDigest chronosWitness = .ok cc := by
  obtain ⟨cert, admitted, -⟩ := accepted
  exact ⟨(retired_kairos_epoch_blocks_admission admitted rfl).1, chronos_ok _ rfl⟩

theorem expired :
    admit kairosStore kairosWitness chronosStore 2000 chronosWitness = .error (.chronos .expired) ∧
      ∃ kc, Kairos.verify Mtc.sha256Hash kairosStore rootDigest kairosWitness = .ok kc := by
  obtain ⟨cert, admitted, -⟩ := accepted
  exact ⟨(revoked_or_expired_chronos_blocks_admission admitted).2.1 2000 (Nat.le_refl _),
    kairos_ok _ rfl⟩

theorem revoked :
    admit kairosStore kairosWitness (chronosStore.revoke ⟨0, 2⟩) now chronosWitness =
        .error (.chronos (.revoked 0)) ∧
      ∃ kc, Kairos.verify Mtc.sha256Hash kairosStore rootDigest kairosWitness = .ok kc := by
  obtain ⟨cert, admitted, -⟩ := accepted
  exact ⟨(revoked_or_expired_chronos_blocks_admission admitted).1 ⟨0, 2⟩ (by decide),
    kairos_ok _ rfl⟩

theorem pruned :
    admit kairosStore kairosWitness (chronosStore.prune 1) now chronosWitness =
        .error (.chronos (.pruned 0 1)) ∧
      ∃ kc, Kairos.verify Mtc.sha256Hash kairosStore rootDigest kairosWitness = .ok kc := by
  obtain ⟨cert, admitted, -⟩ := accepted
  exact ⟨(pruned_chronos_blocks_admission admitted (by decide)).1, kairos_ok _ rfl⟩

end Silmaril.Proofs.Elf.Link.Storeld.Admission.Example

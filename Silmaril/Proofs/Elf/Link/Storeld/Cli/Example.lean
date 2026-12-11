module

public import Silmaril.Elf.Link.Storeld.Cli.ExampleDefs
public import Silmaril.Elf.Link.Storeld.Cli.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Example
public import Silmaril.Proofs.Elf.Link.Storeld.Cli.Admitted

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Cli.Example

open Silmaril.Formats
open Silmaril.Process.LPS
open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Cli
open Silmaril.Elf.Link.Storeld.Cli.Example
open Silmaril.Elf.Link.Storeld.Admission.Example
open Silmaril.Elf.Link.Storeld.Example (rootDigest rootImage)

theorem files_decode :
    Admission.Kairos.TrustStore.decode kairosStore.encode = some kairosStore ∧
    Admission.Kairos.Witness.decode kairosWitness.encode = some kairosWitness ∧
    Admission.Kairos.TrustStore.decode kairosStoreCoalesced.encode = some kairosStoreCoalesced ∧
    Admission.Kairos.Witness.decode (kairosWitness.coalesce 1 coalesceProof).encode =
      some (kairosWitness.coalesce 1 coalesceProof) ∧
    Admission.Kairos.TrustStore.decode (kairosStore.retire 3).encode = some (kairosStore.retire 3) ∧
    Admission.Chronos.TrustStore.decode chronosStore.encode = some chronosStore ∧
    Admission.Chronos.Witness.decode chronosWitness.encode = some chronosWitness ∧
    Admission.Chronos.TrustStore.decode (chronosStore.revoke ⟨0, 2⟩).encode =
      some (chronosStore.revoke ⟨0, 2⟩) ∧
    Admission.Chronos.TrustStore.decode (chronosStore.prune 1).encode = some (chronosStore.prune 1) :=
  ⟨Admission.Kairos.TrustStore.decode_encode (by decide),
    Admission.Kairos.Witness.decode_encode (by decide),
    Admission.Kairos.TrustStore.decode_encode (by decide),
    Admission.Kairos.Witness.decode_encode (by decide),
    Admission.Kairos.TrustStore.decode_encode (by decide),
    Admission.Chronos.TrustStore.decode_encode (by decide),
    Admission.Chronos.Witness.decode_encode (by decide),
    Admission.Chronos.TrustStore.decode_encode (by decide),
    Admission.Chronos.TrustStore.decode_encode (by decide)⟩

theorem admitted :
    ∃ cert, (⟨kairosStore, kairosWitness, chronosStore, now, chronosWitness⟩ : AdmissionInput).check
      SysLoader.sha256 SysLoader.Example.filesystem rootImage.name (some rootDigest)
      Mtc.sha256Hash = .ok cert := by
  obtain ⟨cert, h, -⟩ := Admission.Example.accepted
  exact ⟨cert, h⟩

theorem accepted_ok (args : List Fs.Path) :
    ∃ acc, run kairosStore kairosWitness chronosStore now chronosWitness args = .ok acc := by
  obtain ⟨cert, h⟩ := admitted
  exact ⟨_, Proofs.Elf.Link.Storeld.Cli.dispatchAdmitted_of_check_ok h⟩

theorem accepted (args : List Fs.Path) :
    ∃ acc, run kairosStore kairosWitness chronosStore now chronosWitness args = .ok acc ∧
      acc.argv = Upstream.wrapperArgs rootImage.name args := by
  obtain ⟨acc, h⟩ := accepted_ok args
  obtain ⟨cert, -, rfl⟩ := dispatchAdmitted_ok_cert h
  exact ⟨_, h, rfl⟩

theorem coalesced (args : List Fs.Path) :
    run kairosStoreCoalesced (kairosWitness.coalesce 1 coalesceProof) chronosStore now
      chronosWitness args = run kairosStore kairosWitness chronosStore now chronosWitness args := by
  obtain ⟨acc, h⟩ := accepted_ok args
  rw [h]
  have := dispatchAdmitted_coalesce_preserves h rfl Admission.Example.coalesced
  exact this

theorem retired (args : List Fs.Path) :
    run (kairosStore.retire 3) kairosWitness chronosStore now chronosWitness args =
      .error (.kairos (.retiredEpoch 3)) := by
  obtain ⟨acc, h⟩ := accepted_ok args
  have := dispatchAdmitted_retire_rejects (epoch := 3) h rfl
  exact this

/-- The clock verdicts at `t`. -/
theorem clock (args : List Fs.Path) (t : Nat) :
    run kairosStore kairosWitness chronosStore t chronosWitness args =
      if t < 1000 then .error (.chronos .notYetValid)
      else if 2000 ≤ t then .error (.chronos .expired)
      else if t < 1100 then .error (.chronos .futureLandmark)
      else if 600 < t - 1100 then .error (.chronos .staleLandmark)
      else run kairosStore kairosWitness chronosStore now chronosWitness args := by
  obtain ⟨acc, h⟩ := accepted_ok args
  obtain ⟨lm, found, clock⟩ := dispatchAdmitted_clock h
  have pinned : chronosStore.landmarks[chronosWitness.landmarkIdx]? = some chronosLandmark := rfl
  obtain rfl : chronosLandmark = lm := Option.some.inj (pinned.symm.trans found)
  rw [h]
  exact clock t

theorem expired (args : List Fs.Path) :
    run kairosStore kairosWitness chronosStore 2000 chronosWitness args =
      .error (.chronos .expired) := by
  rw [clock]; simp

theorem notYetValid (args : List Fs.Path) :
    run kairosStore kairosWitness chronosStore 999 chronosWitness args =
      .error (.chronos .notYetValid) := by
  rw [clock]; simp

theorem futureLandmark (args : List Fs.Path) :
    run kairosStore kairosWitness chronosStore 1050 chronosWitness args =
      .error (.chronos .futureLandmark) := by
  rw [clock]; simp

theorem staleLandmark (args : List Fs.Path) :
    run kairosStore kairosWitness chronosStore 1701 chronosWitness args =
      .error (.chronos .staleLandmark) := by
  rw [clock]; simp

theorem revoked (args : List Fs.Path) :
    run kairosStore kairosWitness (chronosStore.revoke ⟨0, 2⟩) now chronosWitness args =
      .error (.chronos (.revoked 0)) := by
  obtain ⟨acc, h⟩ := accepted_ok args
  exact (dispatchAdmitted_expired_or_revoked_chronos_rejects h).1 ⟨0, 2⟩ (by decide)

theorem pruned (args : List Fs.Path) :
    run kairosStore kairosWitness (chronosStore.prune 1) now chronosWitness args =
      .error (.chronos (.pruned 0 1)) := by
  obtain ⟨acc, h⟩ := accepted_ok args
  exact (dispatchAdmitted_expired_or_revoked_chronos_rejects h).2.1 1 (by decide)

end Silmaril.Proofs.Elf.Link.Storeld.Cli.Example

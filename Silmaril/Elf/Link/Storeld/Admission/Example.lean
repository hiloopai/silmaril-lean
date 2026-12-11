module

public import Silmaril.Elf.Link.Storeld.Admission.ExampleDefs
public import Silmaril.Elf.Link.Storeld.Admission.Thms
public import Silmaril.Elf.Link.Storeld.SysLoader.Example
import Silmaril.Proofs.Elf.Link.Storeld.Admission.Example

/-!
# Admission of the STORELD1 fixture

`Admission.check` with `SysLoader.sha256` on the three-image fixture filesystem and
`Mtc.sha256Hash` on both logs (`ExampleDefs`). The known answers tie the constants to the
definitions: the root's SHA-256 bytes, the log leaves, the landmark hashes and the proofs.
The six scenarios follow from the general theorems of `Admission.Thms` and one accepted check.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission.Example

open Silmaril.Formats
open Silmaril.Elf.Link.Storeld.Example (rootDigest rootFile)

/-! ## Known answers -/

/-- The digest both logs carry for the root is the SHA-256 output
`71d2fc7b…0915` of the root file, byte for byte. -/
theorem rootDigest_bytes : Mtc.Digest.ofBitVecLE rootDigest =
    hex 0x71d2fc7bb236cbe4426c1e62988ede71ff8c2f2f0f5bed2b16bf5b8eea560915 := by
  decide +kernel

theorem rootFile_sha256Hash :
    Mtc.sha256Hash (rootFile.bytes.toList.map UInt8.ofBitVec) = Mtc.Digest.ofBitVecLE rootDigest := by
  rw [← SysLoader.Example.root_sha256, sha256_eq_sha256Hash, Mtc.Digest.ofBitVecLE_toBitVecLE]

theorem kairosEntry_leaf : Mtc.hashLeaf Mtc.sha256Hash kairosEntry.encode =
    hex 0x84f395380ba0f4a65191f74c5f77c5c60b376596e0ce714ad83f126f3418ad89 := by
  decide +kernel

theorem chronosEntry_leaf : Mtc.hashLeaf Mtc.sha256Hash chronosEntry.encode =
    hex 0x1fcb7c78ae6a3f32c9ec784faddbfa24191d8c4fb90c635985f749477d0e3fe6 := by
  decide +kernel

theorem kairosLog_encodable : ∀ e ∈ kairosLog, e.Encodable := by decide

theorem chronosLog_encodable : ∀ e ∈ chronosLog, e.Encodable := by decide

theorem kairosLandmark_matches : kairosLandmark.Matches Mtc.sha256Hash kairosLog :=
  ⟨by decide, by decide +kernel⟩

theorem kairosCoalesced_matches : kairosCoalesced.Matches Mtc.sha256Hash kairosLog :=
  ⟨by decide, by decide +kernel⟩

theorem chronosLandmark_matches : chronosLandmark.Matches Mtc.sha256Hash chronosLog :=
  ⟨by decide, by decide +kernel⟩

theorem kairosWitness_honest :
    kairosWitness = Kairos.Witness.ofLog Mtc.sha256Hash kairosLog 0 ⟨0, 2⟩ 0 kairosEntry := by
  decide +kernel

theorem coalesceProof_honest :
    coalesceProof = Mtc.subtreeProof Mtc.sha256Hash (kairosLog.map Kairos.Entry.encode) ⟨0, 2⟩ ⟨0, 4⟩ := by
  decide +kernel

theorem chronosWitness_honest :
    chronosWitness = Chronos.Witness.ofLog Mtc.sha256Hash chronosLog 0 ⟨0, 3⟩ 0 chronosEntry := by
  decide +kernel

/-! ## Scenarios -/

/-- 1. The fixture is admitted, for the digest of the root file read from the filesystem. -/
theorem accepted :
    ∃ cert, admit kairosStore kairosWitness chronosStore now chronosWitness = .ok cert ∧
      cert.preflight.rootDigest = rootDigest :=
  Proofs.Elf.Link.Storeld.Admission.Example.accepted

/-- 2. Coalescing `[0, 2)` into `[0, 4)` adds the landmark at index 1… -/
theorem coalesced :
    kairosStore.coalesce Mtc.sha256Hash 0 kairosCoalesced coalesceProof =
      some (kairosStoreCoalesced, 1) :=
  Proofs.Elf.Link.Storeld.Admission.Example.coalesced

/-- …and the old witness, extended by the containment proof, is admitted under it. -/
theorem coalesced_accepted :
    ∃ cert, admit kairosStoreCoalesced (kairosWitness.coalesce 1 coalesceProof) chronosStore now
      chronosWitness = .ok cert :=
  Proofs.Elf.Link.Storeld.Admission.Example.coalesced_accepted

/-- 3. Retiring epoch 3 refuses in Kairos while Chronos still clears the root. -/
theorem retired :
    admit (kairosStore.retire 3) kairosWitness chronosStore now chronosWitness =
        .error (.kairos (.retiredEpoch 3)) ∧
      ∃ cc, Chronos.verify Mtc.sha256Hash chronosStore now rootDigest chronosWitness = .ok cc :=
  Proofs.Elf.Link.Storeld.Admission.Example.retired

/-- 4. At `notAfter` the entry has expired, while Kairos still admits the root. -/
theorem expired :
    admit kairosStore kairosWitness chronosStore 2000 chronosWitness = .error (.chronos .expired) ∧
      ∃ kc, Kairos.verify Mtc.sha256Hash kairosStore rootDigest kairosWitness = .ok kc :=
  Proofs.Elf.Link.Storeld.Admission.Example.expired

/-- 5. Revoking `[0, 2)` refuses index 0, while Kairos still admits the root. -/
theorem revoked :
    admit kairosStore kairosWitness (chronosStore.revoke ⟨0, 2⟩) now chronosWitness =
        .error (.chronos (.revoked 0)) ∧
      ∃ kc, Kairos.verify Mtc.sha256Hash kairosStore rootDigest kairosWitness = .ok kc :=
  Proofs.Elf.Link.Storeld.Admission.Example.revoked

/-- 6. Pruning below index 1 refuses index 0, while Kairos still admits the root. -/
theorem pruned :
    admit kairosStore kairosWitness (chronosStore.prune 1) now chronosWitness =
        .error (.chronos (.pruned 0 1)) ∧
      ∃ kc, Kairos.verify Mtc.sha256Hash kairosStore rootDigest kairosWitness = .ok kc :=
  Proofs.Elf.Link.Storeld.Admission.Example.pruned

end Silmaril.Elf.Link.Storeld.Admission.Example

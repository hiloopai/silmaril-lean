module

public import Silmaril.Elf.Link.Storeld.Cli.ExampleDefs
public import Silmaril.Elf.Link.Storeld.Cli.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Example
import Silmaril.Proofs.Elf.Link.Storeld.Cli.Example

/-!
# The admission fixtures of `storeld-preflight --dump-fixtures`

`storeld-preflight --dump-fixtures DIR` writes the stores and witnesses of
`Admission.ExampleDefs` to `DIR/admission`, encoded with `Admission.Codec`, next to the
filesystem of the accepted Phase 3a fixture in `DIR/ok`. These theorems give the verdict of
`Cli.dispatchAdmitted` on each combination the offline suite runs, pinned to the root's digest.
The files decode to exactly these stores and witnesses (`files_decode`).
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Cli.Example

open Silmaril.Formats
open Silmaril.Process.LPS
open Silmaril.Elf.Link.Storeld.Admission.Example
open Silmaril.Elf.Link.Storeld.Example (rootImage)

/-- Every dumped file decodes to the value it encodes. -/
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
  Proofs.Elf.Link.Storeld.Cli.Example.files_decode

/-- `case accepted`: the loader runs with `--verify -- ROOT ARGS…`. -/
theorem accepted (args : List Fs.Path) :
    ∃ acc, run kairosStore kairosWitness chronosStore now chronosWitness args = .ok acc ∧
      acc.argv = Upstream.wrapperArgs rootImage.name args :=
  Proofs.Elf.Link.Storeld.Cli.Example.accepted args

/-- `case coalesced`: the same dispatch under the coalesced Kairos landmark. -/
theorem coalesced (args : List Fs.Path) :
    run kairosStoreCoalesced (kairosWitness.coalesce 1 coalesceProof) chronosStore now
      chronosWitness args = run kairosStore kairosWitness chronosStore now chronosWitness args :=
  Proofs.Elf.Link.Storeld.Cli.Example.coalesced args

theorem retired (args : List Fs.Path) :
    run (kairosStore.retire 3) kairosWitness chronosStore now chronosWitness args =
      .error (.kairos (.retiredEpoch 3)) :=
  Proofs.Elf.Link.Storeld.Cli.Example.retired args

theorem expired (args : List Fs.Path) :
    run kairosStore kairosWitness chronosStore 2000 chronosWitness args =
      .error (.chronos .expired) :=
  Proofs.Elf.Link.Storeld.Cli.Example.expired args

theorem notYetValid (args : List Fs.Path) :
    run kairosStore kairosWitness chronosStore 999 chronosWitness args =
      .error (.chronos .notYetValid) :=
  Proofs.Elf.Link.Storeld.Cli.Example.notYetValid args

theorem futureLandmark (args : List Fs.Path) :
    run kairosStore kairosWitness chronosStore 1050 chronosWitness args =
      .error (.chronos .futureLandmark) :=
  Proofs.Elf.Link.Storeld.Cli.Example.futureLandmark args

theorem staleLandmark (args : List Fs.Path) :
    run kairosStore kairosWitness chronosStore 1701 chronosWitness args =
      .error (.chronos .staleLandmark) :=
  Proofs.Elf.Link.Storeld.Cli.Example.staleLandmark args

theorem revoked (args : List Fs.Path) :
    run kairosStore kairosWitness (chronosStore.revoke ⟨0, 2⟩) now chronosWitness args =
      .error (.chronos (.revoked 0)) :=
  Proofs.Elf.Link.Storeld.Cli.Example.revoked args

theorem pruned (args : List Fs.Path) :
    run kairosStore kairosWitness (chronosStore.prune 1) now chronosWitness args =
      .error (.chronos (.pruned 0 1)) :=
  Proofs.Elf.Link.Storeld.Cli.Example.pruned args

end Silmaril.Elf.Link.Storeld.Cli.Example

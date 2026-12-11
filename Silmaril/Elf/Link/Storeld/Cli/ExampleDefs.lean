module

public import Silmaril.Elf.Link.Storeld.Cli.Defs
public import Silmaril.Elf.Link.Storeld.Admission.ExampleDefs

/-! `Cli.dispatchAdmitted` on the Phase 3a fixture with the admission inputs of
`Admission.ExampleDefs`, as `storeld-preflight --dump-fixtures` writes them. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Cli.Example

open Silmaril.Formats
open Silmaril.Process.LPS
open Silmaril.Elf.Link.Storeld.Example (rootDigest rootImage)
open Silmaril.Elf.Link.Storeld.SysLoader.Example (filesystem)

/-- `Cli.dispatchAdmitted` on the fixture filesystem, pinned to the root's digest. -/
abbrev run (kairosStore : Admission.Kairos.TrustStore) (kairosWitness : Admission.Kairos.Witness)
    (chronosStore : Admission.Chronos.TrustStore) (now : Nat)
    (chronosWitness : Admission.Chronos.Witness) (args : List Fs.Path) :=
  dispatchAdmitted SysLoader.sha256 filesystem rootImage.name (some rootDigest) Mtc.sha256Hash
    ⟨kairosStore, kairosWitness, chronosStore, now, chronosWitness⟩ args

end Silmaril.Elf.Link.Storeld.Cli.Example

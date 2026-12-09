module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress

open Standard Object Status

theorem address_equation (read : Read) (linear base : Object) :
    entryAddress linear base = eval read Source.addressFormals Source.address (by rfl) ![linear, base] :=
  Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.address_equation read linear base

theorem fixBase_equation (read : Read) (base : Object) :
    fixBase base = eval read Source.fixBaseFormals Source.fixBase (by rfl) (fun _ => base) := rfl

attribute [local irreducible] Rip.logext Object.loghead Object.partInstallWidthLow entryAddress

/-- The extracted first-read binder consumes the normalized address and base. -/
theorem read_equation (read : Read) (linear base state : Object) :
    readEntry read linear base state =
      eval read Source.readFormals Source.read (by rfl) ![linear, base, state] := rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress

module

public import Silmaril.Elf.Link.Storeld.Example.Root.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Example.Root.Run

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

theorem root_wf : checkStoreldWf rootFile = true :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.Root.wf

theorem root_verified : rootComponent.Verified rootFile noScratch :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.Root.verified

end Silmaril.Elf.Link.Storeld.Example

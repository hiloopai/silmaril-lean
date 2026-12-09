module

public import Silmaril.Elf.Link.Storeld.Example.Counter.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Example.Counter.Run

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

theorem counter_wf : checkStoreldWf counterFile = true :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.Counter.wf

theorem counter_verified : counterComponent.Verified counterFile noScratch :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.Counter.verified

theorem counter_relr : counterImage.relrTargets = [0x2008, 0x2010] :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.Counter.relr_targets

end Silmaril.Elf.Link.Storeld.Example

module

public import Silmaril.Elf.Link.Storeld.Example.Leaf.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Example.Leaf.Run

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

theorem leaf_wf : checkStoreldWf leafFile = true :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.Leaf.wf

theorem leaf_verified : leafComponent.Verified leafFile noScratch :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.Leaf.verified

end Silmaril.Elf.Link.Storeld.Example

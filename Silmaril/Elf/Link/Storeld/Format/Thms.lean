module

public import Silmaril.Elf.Link.Storeld.Format.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Format.Checker

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld

theorem checkStoreldWf_sound {b : X86.Link.Blob} (h : checkStoreldWf b = true) : StoreldWf b :=
  Silmaril.Proofs.Elf.Link.Storeld.check_sound h

end Silmaril.Elf.Link.Storeld

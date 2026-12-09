module

public import Silmaril.Elf.Link.Storeld.Example.Leaf.Defs
public import Silmaril.Elf.Link.Storeld.Example.Counter.Defs
public import Silmaril.Elf.Link.Storeld.Example.Root.Defs

/-! The root tail-dispatches to increment, which increments an eight-byte
global and tail-dispatches to the pure leaf. The leaf returns 7. The writable
image also contains a two-word pointer table initialized by a RELR address
entry and a bitmap. -/

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

def closure : Closure :=
  ⟨#[⟨leafFile, leafImage, leafDigest, [], leafBase⟩,
     ⟨counterFile, counterImage, counterDigest, [0], counterBase⟩,
     ⟨rootFile, rootImage, rootDigest, [1], rootBase⟩], ⟨2, by decide⟩⟩

def leafIndex : closure.Index := ⟨0, by decide⟩
def counterIndex : closure.Index := ⟨1, by decide⟩

def components : closure.Components
  | ⟨0, _⟩ => leafComponent
  | ⟨1, _⟩ => counterComponent
  | ⟨2, _⟩ => rootComponent
  | ⟨n + 3, h⟩ => False.elim (by change n + 3 < 3 at h; omega)

end Silmaril.Elf.Link.Storeld.Example

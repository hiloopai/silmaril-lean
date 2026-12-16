module

public import Silmaril.Prelude.PointerMeta.Defs
public import Silmaril.Prelude.Blob.Bytemuck.Defs

/-! # Raw fixed-width storage contains no declared pointer slots -/

@[expose] public section
namespace Silmaril.PointerMeta

instance (n : Nat) : HasPointerInfo (Blob.FixedBytes n) := ⟨.free⟩

example (n : Nat) : PointerFree (Blob.FixedBytes n) := inferInstance

end Silmaril.PointerMeta

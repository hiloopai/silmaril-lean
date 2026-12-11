module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.Pages.Read.Defs

@[expose] public section
namespace Silmaril.Machine.Memory

/-- Preserve holes. A deterministic memory has no inherent finite extent. -/
instance : PageRead.ByteSource Memory := ⟨Memory.readByte?⟩

end Silmaril.Machine.Memory

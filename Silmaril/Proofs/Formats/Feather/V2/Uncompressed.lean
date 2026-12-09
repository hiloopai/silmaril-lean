module

public import Silmaril.Formats.Feather.V2.Uncompressed
-- Kernel evaluation needs the bodies of the private FlatBuffers readers and of
-- `Array.appendList`.
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Init.Data.Array.Basic

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Uncompressed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Uncompressed

private instance : DecidableEq (Except Silmaril.Formats.Arrow.Error FileReader.ObservedFile)
  | .ok a, .ok b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

theorem feather_readRows :
    FileReader.readRows {} feather = .ok ⟨expectedFields, expectedBatches⟩ := by
  decide +kernel

end Silmaril.Proofs.Formats.Feather.V2.Uncompressed

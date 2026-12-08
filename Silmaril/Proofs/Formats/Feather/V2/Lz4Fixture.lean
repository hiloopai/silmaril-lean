module

public import Silmaril.Formats.Feather.V2.Lz4.Fixture
import Silmaril.Formats.Feather.V2.Lz4.Thms
-- Kernel evaluation needs the bodies of the private FlatBuffers readers and of
-- `Array.appendList`, which the LZ4 block expander uses.
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Init.Data.Array.Basic

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Lz4Fixture

open Silmaril Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Lz4
open Silmaril.Formats.Feather.V2.Lz4.Fixture

private instance : DecidableEq (Except Error AbstractTable)
  | .ok a, .ok b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

theorem feather_read : readFile {} feather = .ok expected := by
  decide +kernel

theorem corruptMagic_rejected : codecRejectsTextData (readFile {} corruptMagic) = true := by
  decide +kernel

end Silmaril.Proofs.Formats.Feather.V2.Lz4Fixture

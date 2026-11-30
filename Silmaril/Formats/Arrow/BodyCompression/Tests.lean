module

import Silmaril.Formats.Arrow.BodyCompression.Defs
import Batteries.Data.Except
meta import Silmaril.Formats.Arrow.BodyCompression.Defs
meta import Batteries.Data.Except

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression

private def literal : KBytes :=
  KBytes.ofChunks 1 16 [255, 255, 255, 255, 255, 255, 255, 255, 1, 2, 3, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]

-- An empty descriptor consumes no header even at the start of a literal.
#guard Internal.planBuffer literal ⟨0, 0⟩ = .ok ⟨⟨0, 0⟩, .empty⟩
#guard Internal.planBuffer literal ⟨0, 7⟩ = .error (.truncatedPrefix 7)
#guard Internal.planBuffer literal ⟨0, 11⟩ = .ok ⟨⟨0, 11⟩, .literal⟩

#guard (Internal.expandBuffer {} literal ⟨⟨0, 11⟩, .literal⟩).map
  (fun buffer => buffer.bytes.toList) = .ok [1, 2, 3]

#guard Internal.checkExpansion 8 [⟨⟨0, 11⟩, .literal⟩, ⟨⟨16, 8⟩, .zstd 6⟩] =
  .error (.expansionLimit 9 8)
#guard Internal.checkExpansion 9 [⟨⟨0, 11⟩, .literal⟩, ⟨⟨16, 8⟩, .zstd 6⟩] = .ok ()

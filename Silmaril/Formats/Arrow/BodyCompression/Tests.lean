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

-- An 8 MiB window starts empty. The final raw block advances four retained
-- bytes even though it emits none.
private def historyFrame : KBytes := KBytes.ofChunks 1 21
  [4, 0, 0, 0, 0, 0, 0, 0, 0x28, 0xb5, 0x2f, 0xfd, 0, 0x68, 34, 0, 0, 42, 1, 0, 0]

#guard Internal.checkHistoryWork { historyWork := 7 } historyFrame [⟨⟨0, 21⟩, .zstd 4⟩] =
  .error (.historyWorkLimit 8 7)
#guard Internal.checkHistoryWork { historyWork := 8 } historyFrame [⟨⟨0, 21⟩, .zstd 4⟩] = .ok ()
#guard (Internal.expandBuffer {} historyFrame ⟨⟨0, 21⟩, .zstd 4⟩).map
  (fun buffer => buffer.bytes.toList) = .ok [42, 42, 42, 42]

-- The compressed block emits eight RLE literals from a three-byte payload.
private def compressedHistoryFrame : KBytes := KBytes.ofChunks 1 23
  [8, 0, 0, 0, 0, 0, 0, 0, 0x28, 0xb5, 0x2f, 0xfd, 0x20, 8, 28, 0, 0, 65, 42, 0, 1, 0, 0]

#guard Internal.checkHistoryWork { historyWork := 15 } compressedHistoryFrame [⟨⟨0, 23⟩, .zstd 8⟩] =
  .error (.historyWorkLimit 16 15)
#guard (Internal.expandBuffer {} compressedHistoryFrame ⟨⟨0, 23⟩, .zstd 8⟩).map
  (fun buffer => buffer.bytes.toList) = .ok (List.replicate 8 42)

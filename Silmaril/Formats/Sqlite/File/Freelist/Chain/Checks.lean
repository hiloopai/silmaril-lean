module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.File.Freelist.Chain.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.File.Freelist.Chain.Defs

namespace Silmaril.Formats.Sqlite.File.Freelist

private def owned : ByteArray := include_bytes "../../../Integrity/Ownership/data/owned.db"

private def scan (b : ByteArray) : Option Freelist := (parse? ⟨b⟩).bind freelist?

private def rest : List Nat :=
  [65, 66, 59, 33, 35, 37, 36, 38, 40, 39, 41, 44, 42, 43, 45, 47, 46, 48, 34]

#guard scan owned == some ⟨[51], [53, 58, 64] ++ rest⟩

-- Move the first free leaf into the trunk role, splitting the original
-- array into two ordered lists. All IDs fit in the low byte.
private def writeWords (b : ByteArray) (page : Nat) (words : List Nat) : ByteArray := Id.run do
  let mut bytes := b
  let mut offset := (page - 1) * 512
  for word in words do
    for x in [0, 0, 0, UInt8.ofNat word] do
      bytes := bytes.set! offset x
      offset := offset + 1
  return bytes

private def two : ByteArray :=
  writeWords (writeWords owned 51 [53, 2, 58, 64]) 53 ([0, rest.length] ++ rest)

#guard scan two == some ⟨[51, 53], [58, 64] ++ rest⟩
#guard (scan (writeWords two 53 [51])).isNone                  -- cycle
#guard (scan (writeWords two 51 [53, 2, 53, 64])).isNone       -- later trunk used as leaf
#guard (scan (writeWords two 53 [0, rest.length, 58])).isNone  -- repeated leaf
#guard (scan (two.set! 39 24)).isNone                          -- count mismatch
#guard (scan (two.set! 35 0)).isNone                           -- premature termination

end Silmaril.Formats.Sqlite.File.Freelist

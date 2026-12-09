module

public import Silmaril.Formats.Compression.Zstd.LiteralBlock.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Compression.Zstd.LiteralBlock.SequenceCount

open Silmaril.Formats.Compression.Zstd.LiteralBlock

/-- Every encoded sequence count of the relation is read, leaving the suffix. -/
theorem readSequenceCount_complete {encoded : List UInt8} {count : Nat}
    (wire : SequenceCountWire encoded count) (rest : List UInt8) :
    readSequenceCount (encoded ++ rest) = .ok (count, rest) := by
  cases wire with
  | short byte small => simp [readSequenceCount, small]
  | medium first second large below =>
    have notSmall : ¬ first.toNat < 128 := by omega
    have notLong : ¬ first.toNat = 255 := by omega
    simp [readSequenceCount, notSmall, notLong]
  | long lo hi => simp [readSequenceCount]

end Silmaril.Proofs.Formats.Compression.Zstd.LiteralBlock.SequenceCount

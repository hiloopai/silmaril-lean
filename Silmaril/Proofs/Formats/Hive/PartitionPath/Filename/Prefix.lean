module

public import Silmaril.Formats.Hive.PartitionPath.Filename.Prefix.Defs

public section

namespace Silmaril.Proofs.Formats.Hive.PartitionPath.Filename.Prefix

open Silmaril.Formats.Hive.PartitionPath Silmaril.Formats.Hive.PartitionPath.Filename

theorem parse_ok_iff (maxFilenameBytes : Nat) (keys : List String) (encoding : Positional.Encoding)
    (options : Options) (directory leaf : String) (entries : Partition) :
    Prefix.parse maxFilenameBytes keys encoding options directory leaf = .ok entries ↔
      leaf.utf8ByteSize ≤ maxFilenameBytes ∧
      ∃ raw, prefixTokens leaf = .ok raw ∧ Positional.Prefix.parseSegments keys encoding options raw = .ok entries := by
  by_cases size : leaf.utf8ByteSize ≤ maxFilenameBytes
  · cases tokens : prefixTokens leaf <;>
      simp [Prefix.parse, Nat.not_lt.mpr size, size, tokens, Except.bind]
  · simp [Prefix.parse, Nat.lt_of_not_ge size, size]

end Silmaril.Proofs.Formats.Hive.PartitionPath.Filename.Prefix

module

public import Silmaril.Formats.Hive.PartitionPath.Filename.Prefix.Defs
import Silmaril.Proofs.Formats.Hive.PartitionPath.Filename.Prefix

public section

namespace Silmaril.Formats.Hive.PartitionPath.Filename.Prefix

/-- Successful parsing keeps the leaf byte bound and binds its initial keys
from the original filename tokens. -/
theorem parse_ok_iff (maxFilenameBytes : Nat) (keys : List String) (encoding : Positional.Encoding)
    (options : Options) (directory leaf : String) (entries : Partition) :
    parse maxFilenameBytes keys encoding options directory leaf = .ok entries ↔
      leaf.utf8ByteSize ≤ maxFilenameBytes ∧
      ∃ raw, prefixTokens leaf = .ok raw ∧ Positional.Prefix.parseSegments keys encoding options raw = .ok entries :=
  Proofs.Formats.Hive.PartitionPath.Filename.Prefix.parse_ok_iff
    maxFilenameBytes keys encoding options directory leaf entries

end Silmaril.Formats.Hive.PartitionPath.Filename.Prefix

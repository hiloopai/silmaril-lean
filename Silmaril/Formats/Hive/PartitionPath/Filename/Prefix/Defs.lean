module

public import Silmaril.Formats.Hive.PartitionPath.Filename.Defs
public import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Defs

/-! Filename partitions with optional trailing assignments. -/

@[expose] public section

namespace Silmaril.Formats.Hive.PartitionPath.Filename.Prefix

/-- Split the bounded leaf at its last literal underscore. The nonempty
suffix remains opaque. Assign the earlier tokens to the initial declared
keys, with omitted trailing keys absent. -/
def parse (maxFilenameBytes : Nat) (keys : List String) (encoding : Positional.Encoding)
    (options : Options) (_directory leaf : String) : Except Error Partition :=
  if maxFilenameBytes < leaf.utf8ByteSize then .error (.filenameByteLimit maxFilenameBytes leaf.utf8ByteSize)
  else (prefixTokens leaf).bind (Positional.Prefix.parseSegments keys encoding options)

end Silmaril.Formats.Hive.PartitionPath.Filename.Prefix

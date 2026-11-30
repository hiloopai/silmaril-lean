module

public import Silmaril.Formats.Hive.PartitionPath.Positional.Defs

/-! Positional directories where only trailing fields may be absent. -/

@[expose] public section

namespace Silmaril.Formats.Hive.PartitionPath.Positional.Prefix

/-- Assign nonempty directory segments to the initial declared keys.
Omitted trailing keys have no entry. The complete ordered key declaration
is checked even when the directory is empty. -/
def parse (maxDirectoryBytes : Nat) (keys : List String) (encoding : Encoding)
    (options : Options) (directory : String) : Except Error Partition :=
  if maxDirectoryBytes < directory.utf8ByteSize then
    .error (.directoryByteLimit maxDirectoryBytes directory.utf8ByteSize)
  else
    let raw := segments directory
    if keys.length < raw.length then .error (.segmentArity keys.length raw.length)
    else (validateKeys keys).bind fun _ => parseSegments (keys.take raw.length) encoding options raw

end Silmaril.Formats.Hive.PartitionPath.Positional.Prefix

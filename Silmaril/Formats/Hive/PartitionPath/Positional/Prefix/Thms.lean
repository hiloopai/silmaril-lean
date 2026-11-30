module

public import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Defs
import Silmaril.Proofs.Formats.Hive.PartitionPath.Positional.Prefix

public section

namespace Silmaril.Formats.Hive.PartitionPath.Positional.Prefix

/-- A successful token sequence gives exactly the present initial assignments. -/
theorem parseSegments_ok_iff (keys : List String) (encoding : Encoding)
    (options : Options) (raw : List String) (entries : Partition) :
    parseSegments keys encoding options raw = .ok entries ↔
      raw.length ≤ keys.length ∧ validateKeys keys = .ok () ∧
      ∃ values, raw.mapM (decodeSegment encoding) = .ok values ∧
        entries = (keys.take raw.length).zip (values.map some) ∧ validate options entries = .ok () :=
  Proofs.Formats.Hive.PartitionPath.Positional.Prefix.parseSegments_ok_iff keys encoding options raw entries

/-- A successful directory assigns the decoded segments to the initial
declared keys, with the byte bound, arity bound and key policy checked. -/
theorem parse_ok_iff (maxDirectoryBytes : Nat) (keys : List String) (encoding : Encoding)
    (options : Options) (directory : String) (entries : Partition) :
    parse maxDirectoryBytes keys encoding options directory = .ok entries ↔
      directory.utf8ByteSize ≤ maxDirectoryBytes ∧ (segments directory).length ≤ keys.length ∧
      validateKeys keys = .ok () ∧
      ∃ values, (segments directory).mapM (decodeSegment encoding) = .ok values ∧
        entries = (keys.take (segments directory).length).zip (values.map some) ∧
        validate options entries = .ok () :=
  Proofs.Formats.Hive.PartitionPath.Positional.Prefix.parse_ok_iff
    maxDirectoryBytes keys encoding options directory entries

/-- The assigned keys form the prefix of the declaration and every assigned
value is present. Missing trailing keys remain absent. -/
theorem parse_keys_present {maxDirectoryBytes : Nat} {keys : List String} {encoding : Encoding}
    {options : Options} {directory : String} {entries : Partition}
    (parsed : parse maxDirectoryBytes keys encoding options directory = .ok entries) :
    entries.map Prod.fst = keys.take (segments directory).length ∧
      ∀ entry ∈ entries, entry.2.isSome = true :=
  Proofs.Formats.Hive.PartitionPath.Positional.Prefix.parse_keys_present parsed

end Silmaril.Formats.Hive.PartitionPath.Positional.Prefix

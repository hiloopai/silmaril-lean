module

public import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Defs
import Silmaril.Formats.Hive.PartitionPath.Positional.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.PartitionPath.Positional.Prefix

open Silmaril.Formats.Hive.PartitionPath Silmaril.Formats.Hive.PartitionPath.Positional

theorem parseSegments_ok_iff (keys : List String) (encoding : Encoding)
    (options : Options) (raw : List String) (entries : Partition) :
    Prefix.parseSegments keys encoding options raw = .ok entries ↔
      raw.length ≤ keys.length ∧ validateKeys keys = .ok () ∧
      ∃ values, raw.mapM (decodeSegment encoding) = .ok values ∧
        entries = (keys.take raw.length).zip (values.map some) ∧ validate options entries = .ok () := by
  by_cases arity : raw.length ≤ keys.length
  · cases checked : validateKeys keys <;>
      simp [Prefix.parseSegments, Nat.not_lt.mpr arity, arity, checked,
        Except.bind, Positional.parseSegments_ok_iff, Nat.min_eq_left arity]
  · simp [Prefix.parseSegments, Nat.lt_of_not_ge arity, arity]

theorem parse_ok_iff (maxDirectoryBytes : Nat) (keys : List String) (encoding : Encoding)
    (options : Options) (directory : String) (entries : Partition) :
    Prefix.parse maxDirectoryBytes keys encoding options directory = .ok entries ↔
      directory.utf8ByteSize ≤ maxDirectoryBytes ∧ (segments directory).length ≤ keys.length ∧
      validateKeys keys = .ok () ∧
      ∃ values, (segments directory).mapM (decodeSegment encoding) = .ok values ∧
        entries = (keys.take (segments directory).length).zip (values.map some) ∧
        validate options entries = .ok () := by
  by_cases size : directory.utf8ByteSize ≤ maxDirectoryBytes
  · simp [Prefix.parse, Nat.not_lt.mpr size, size, parseSegments_ok_iff]
  · simp [Prefix.parse, Nat.lt_of_not_ge size, size]

theorem parse_keys_present {maxDirectoryBytes : Nat} {keys : List String} {encoding : Encoding}
    {options : Options} {directory : String} {entries : Partition}
    (parsed : Prefix.parse maxDirectoryBytes keys encoding options directory = .ok entries) :
    entries.map Prod.fst = keys.take (segments directory).length ∧
      ∀ entry ∈ entries, entry.2.isSome = true := by
  obtain ⟨_, arity, _, decoded⟩ := (parse_ok_iff _ _ _ _ _ _).mp parsed
  exact parseSegments_keys_present ((Positional.parseSegments_ok_iff _ _ _ _ _).mpr
    ⟨by simp [Nat.min_eq_left arity], decoded⟩)

end Silmaril.Proofs.Formats.Hive.PartitionPath.Positional.Prefix

module

import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Thms
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Thms
meta import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Defs

namespace Silmaril.Formats.Hive

#guard match PartitionPath.Positional.Prefix.parse 16 ["region", "rank"] .uri {} "caf%C3%A9%2F" with
  | .ok entries => entries == [("region", some "café/")]
  | .error _ => false

#guard match PartitionPath.Positional.Prefix.parse 16 ["region", "rank"] .literal {} "" with
  | .ok entries => entries.isEmpty
  | .error _ => false

/--
info: 'Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.parse_ok_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionPath.Positional.Prefix.parse_ok_iff

/--
info: 'Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.parse_keys_present'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionPath.Positional.Prefix.parse_keys_present

/--
info: 'Silmaril.Formats.Hive.Manifest.PositionalPrefix.prepare_paths'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Manifest.PositionalPrefix.prepare_paths

/--
info: 'Silmaril.Formats.Hive.Manifest.PositionalPrefix.prepare_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Manifest.PositionalPrefix.prepare_cells

/--
info: 'Silmaril.Formats.Hive.Manifest.PositionalPrefix.scan_eq_reference'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Manifest.PositionalPrefix.scan_eq_reference

end Silmaril.Formats.Hive

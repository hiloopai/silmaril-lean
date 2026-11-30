module

import Silmaril.Formats.Hive.PartitionPath.Filename.Prefix.Thms
import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Thms
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.FilenamePrefix.Thms
meta import Silmaril.Formats.Hive.PartitionPath.Filename.Prefix.Defs

namespace Silmaril.Formats.Hive

#guard match PartitionPath.Filename.Prefix.parse 32 ["region", "rank"] .uri {}
    "rank=20" "west%5Feast_tail%GG.parquet" with
  | .ok entries => entries == [("region", some "west_east")]
  | .error _ => false

#guard match PartitionPath.Filename.Prefix.parse 32 ["region", "rank"] .literal {} "" "bare.parquet" with
  | .ok entries => entries.isEmpty
  | .error _ => false

/--
info: 'Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.parseSegments_ok_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionPath.Positional.Prefix.parseSegments_ok_iff

/--
info: 'Silmaril.Formats.Hive.PartitionPath.Filename.Prefix.parse_ok_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionPath.Filename.Prefix.parse_ok_iff

/--
info: 'Silmaril.Formats.Hive.Manifest.FilenamePrefix.prepare_paths'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Manifest.FilenamePrefix.prepare_paths

/--
info: 'Silmaril.Formats.Hive.Manifest.FilenamePrefix.prepare_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Manifest.FilenamePrefix.prepare_cells

/--
info: 'Silmaril.Formats.Hive.Manifest.FilenamePrefix.scan_eq_reference'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Manifest.FilenamePrefix.scan_eq_reference

end Silmaril.Formats.Hive

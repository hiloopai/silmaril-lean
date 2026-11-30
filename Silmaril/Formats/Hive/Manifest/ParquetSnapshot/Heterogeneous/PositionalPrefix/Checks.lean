module

import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.PositionalPrefix.Thms
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.PositionalPrefix.Defs

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix

private def schema : Schema :=
  ⟨#[], ⟨#[⟨"rank", .int32 false, .asNull⟩, ⟨"region", .utf8 true, .asNull⟩]⟩⟩

#guard match prepareFile schema 24 .uri {} "-17/caf%C3%A9%2f/z%41.parquet" with
  | .ok file =>
    file.path.declared == "-17/caf%C3%A9%2f/z%41.parquet" &&
      (show Option Int32 from file.cells ⟨0, by decide⟩) == some (-17) &&
      (show Option String from file.cells ⟨1, by decide⟩) == some "café/"
  | _ => false

#guard match prepareFile schema 24 .literal {} "9/middle.parquet" with
  | .ok file =>
    (show Option Int32 from file.cells ⟨0, by decide⟩) == some 9 && (file.cells ⟨1, by decide⟩).isNone
  | _ => false

#guard match discover schema 24 .uri {} ⟨4, 80⟩ ["_SUCCESS", "9/f.parquet", "9/f.parquet", "ignored"] with
  | .ok files => files == [("9/f.parquet", 1), ("9/f.parquet", 2)]
  | _ => false

#guard match discover schema 24 .uri {} ⟨4, 80⟩ ["_SUCCESS", "f.parquet"] with
  | .error (.entry 1 "f.parquet" (.requiredNull "rank")) => true
  | _ => false

#guard match prepareFile schema 4 .uri {} "9/é東/f.parquet" with
  | .error (.path (.partitionPath "9/é東/f.parquet" (.directoryByteLimit 4 7))) => true
  | _ => false

/--
info: 'Silmaril.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix.prepareFile_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prepareFile_cells

/--
info: 'Silmaril.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix.discover_occurrences'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms discover_occurrences

/--
info: 'Silmaril.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix.readFile_direct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms readFile_direct

/--
info: 'Silmaril.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix.scan_eq_reference'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scan_eq_reference

end Silmaril.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix

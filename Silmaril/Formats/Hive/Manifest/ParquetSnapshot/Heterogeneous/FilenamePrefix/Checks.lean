module

import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.FilenamePrefix.Thms
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.FilenamePrefix.Defs

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix

private def schema : Schema :=
  ⟨#[], ⟨#[⟨"rank", .int32 false, .asNull⟩, ⟨"region", .utf8 true, .asNull⟩]⟩⟩

#guard match prepareFile schema 80 .uri {} "ignored/%GG/-17_caf%C3%A9%5f_tail%GG.parquet" with
  | .ok file =>
    file.path.declared == "ignored/%GG/-17_caf%C3%A9%5f_tail%GG.parquet" &&
      (show Option Int32 from file.cells ⟨0, by decide⟩) == some (-17) &&
      (show Option String from file.cells ⟨1, by decide⟩) == some "café_"
  | _ => false

#guard match prepareFile schema 24 .literal {} "rank=99/9_middle.parquet" with
  | .ok file =>
    (show Option Int32 from file.cells ⟨0, by decide⟩) == some 9 && (file.cells ⟨1, by decide⟩).isNone
  | _ => false

#guard match discover schema 24 .uri {} ⟨4, 80⟩ ["_SUCCESS", "9_f.parquet", "9_f.parquet", "ignored"] with
  | .ok files => files == [("9_f.parquet", 1), ("9_f.parquet", 2)]
  | _ => false

#guard match discover schema 24 .uri {} ⟨4, 80⟩ ["_SUCCESS", "9/f.parquet"] with
  | .error (.entry 1 "9/f.parquet" (.requiredNull "rank")) => true
  | _ => false

#guard match prepareFile schema 24 .uri {} "9_é_" with
  | .error (.path (.partitionPath "9_é_" .missingFilenameSuffix)) => true
  | _ => false

#guard match prepareFile schema 5 .uri {} "9_é_x" with
  | .error (.path (.partitionPath "9_é_x" (.filenameByteLimit 5 6))) => true
  | _ => false

/--
info: 'Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix.prepareFile_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prepareFile_cells

/--
info: 'Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix.discover_occurrences'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms discover_occurrences

/--
info: 'Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix.readFile_direct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms readFile_direct

/--
info: 'Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix.scan_eq_reference'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scan_eq_reference

end Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix

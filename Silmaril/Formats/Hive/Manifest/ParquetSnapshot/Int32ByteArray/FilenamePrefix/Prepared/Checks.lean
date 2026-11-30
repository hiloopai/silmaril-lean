module

import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.FilenamePrefix.Prepared.Thms

open Silmaril.Formats.Hive.Manifest.FilenamePrefix.Prepared

/--
info: 'Silmaril.Formats.Hive.Manifest.FilenamePrefix.Prepared.Checked.paths_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.paths_eq

/--
info: 'Silmaril.Formats.Hive.Manifest.FilenamePrefix.Prepared.Checked.run_eq_scan'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.run_eq_scan

/--
info: 'Silmaril.Formats.Hive.Manifest.FilenamePrefix.Prepared.prepare_run_eq_scan'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prepare_run_eq_scan

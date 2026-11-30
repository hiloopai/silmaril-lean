module

import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Prepared.Thms

namespace Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared

/--
error: Unknown constant `Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared.Checked.mk`
-/
#guard_msgs in
#check Checked.mk

/--
info: 'Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared.prepare_files_eq_reference'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prepare_files_eq_reference

/--
info: 'Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared.Checked.run_equivalent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.run_equivalent

end Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared

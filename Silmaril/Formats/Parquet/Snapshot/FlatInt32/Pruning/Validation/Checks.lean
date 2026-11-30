module

import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Thms

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation

/--
error: Unknown constant
`Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Checked.mk`
-/
#guard_msgs (whitespace := lax) in
#check Checked.mk

/--
info: 'Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Checked.inputSound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.inputSound

/--
info: 'Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Checked.checkEOF_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.checkEOF_sound

/--
info: 'Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Checked.prunedSource_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.prunedSource_spec

/--
info: 'Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Checked.scan_equivalent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.scan_equivalent

end Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation

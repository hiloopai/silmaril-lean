module

import Silmaril.Logic.Smt.NelsonOppen.Classic.Examples
import Silmaril.Logic.Smt.NelsonOppen.Classic.Thms

open Silmaril.Logic.Smt.NelsonOppen.Classic

/--
info: 'Silmaril.Logic.Smt.NelsonOppen.Classic.holds_nonemptySentence_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holds_nonemptySentence_iff

/--
info: 'Silmaril.Logic.Smt.NelsonOppen.Classic.satisfies_nonemptyTheory_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms satisfies_nonemptyTheory_iff

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.Classic.quantifierFree_arrangement' does not depend on any axioms -/
#guard_msgs in
#print axioms quantifierFree_arrangement

/--
info: 'Silmaril.Logic.Smt.NelsonOppen.Classic.classicalCombinedSat_iff_arrangements' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms classicalCombinedSat_iff_arrangements

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.Classic.stablyInfinite_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stablyInfinite_empty

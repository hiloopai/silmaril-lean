module

import Silmaril.Logic.Smt.NelsonOppen.Composition.Thms

open Silmaril.Logic.Smt.NelsonOppen

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.equicardinalSat_of_combinedSat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equicardinalSat_of_combinedSat

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.combinedSat_of_equicardinalSat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combinedSat_of_equicardinalSat

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.combinedSat_iff_equicardinalSat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combinedSat_iff_equicardinalSat

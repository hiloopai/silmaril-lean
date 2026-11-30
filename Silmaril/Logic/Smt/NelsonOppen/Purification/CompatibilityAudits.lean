module

import Silmaril.Logic.Smt.NelsonOppen.Purification.QuantifierFree.Thms
import Silmaril.Logic.Smt.NelsonOppen.Purification.Composition.Thms

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.purify_quantifierFree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.purify_quantifierFree

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.sideSat_literals_iff_combinedSat_purify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.sideSat_literals_iff_combinedSat_purify

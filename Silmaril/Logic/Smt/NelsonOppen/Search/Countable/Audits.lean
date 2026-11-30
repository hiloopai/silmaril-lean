module
import Silmaril.Logic.Smt.NelsonOppen.Search.Countable.Thms
open Silmaril.Logic.Smt.NelsonOppen

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.holds_inhabitedSentence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holds_inhabitedSentence

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.combinedSat_iff_arrangements_of_stablyInfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combinedSat_iff_arrangements_of_stablyInfinite

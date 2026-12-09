module

import Silmaril.Cerberus.MemoryModel.RC11.Thms

@[expose] public section

namespace Silmaril.Tests.Cerberus.MemoryModelRC11

open Silmaril.Cerberus.MemoryModel.RC11

example : sbRC11 := sb_rc11
example : ¬ sbGraph.sc sbWitness := sb_not_sc
example : sbRC11 ∧ ¬ sbGraph.sc sbWitness := sb_verdict
example : readThenWriteGraph.sc readThenWriteWitness := sc_read_then_write
example : ¬ backwardsRfGraph.sc backwardsRfWitness := backwards_rf_not_sc
example : duplicateRfGraph.wellFormed duplicateRfWitness = false := duplicate_rf_rejected
example : wrongValueGraph.wellFormed wrongValueWitness = false := wrong_value_rf_rejected
example : wrongFrGraph.wellFormed wrongFrWitness = false := wrong_fr_rejected

end Silmaril.Tests.Cerberus.MemoryModelRC11

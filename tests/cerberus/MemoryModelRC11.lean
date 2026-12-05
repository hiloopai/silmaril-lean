module

import Silmaril.Cerberus.MemoryModel.RC11.Thms

@[expose] public section

namespace Silmaril.Tests.Cerberus.MemoryModelRC11

open Silmaril.Cerberus.MemoryModel.RC11

example : sbRC11 := sb_rc11
example : ¬ sbGraph.sc sbWitness := sb_not_sc
example : sbRC11 ∧ ¬ sbGraph.sc sbWitness := sb_verdict

end Silmaril.Tests.Cerberus.MemoryModelRC11

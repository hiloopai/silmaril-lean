module

import Silmaril.SSA.StageValid.Thms
import tests.ssa.«stage-valid».Feedback
import tests.ssa.«stage-valid».Liberal
import tests.ssa.«stage-valid».Sound

/-! Replay the independent stage proofs and the standard-heap clients.
Both feedback and the soundness control depend on the fork client. -/

module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs

/-! Codec equalities and scope checks for the source examples. -/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples

theorem identity_code :
    encode identity = identityBits ∧ decode identityBits = some identity ∧ Closed identity :=
  by decide +kernel

theorem false_code :
    encode falseTerm = falseBits ∧ decode falseBits = some falseTerm ∧ Closed falseTerm :=
  by decide +kernel

theorem true_code :
    encode trueTerm = trueBits ∧ decode trueBits = some trueTerm ∧ Closed trueTerm :=
  by decide +kernel

theorem selfApply_code :
    encode selfApply = selfApplyBits ∧ decode selfApplyBits = some selfApply ∧ Closed selfApply :=
  by decide +kernel

theorem constantFalse_code :
    encode constantFalse = constantFalseBits ∧ decode constantFalseBits = some constantFalse ∧
      Closed constantFalse := by decide +kernel

theorem pair_code :
    encode pair = pairBits ∧ decode pairBits = some pair ∧ Closed pair := by decide +kernel

theorem omega_code :
    encode omega = omegaBits ∧ decode omegaBits = some omega ∧ Closed omega := by decide +kernel

theorem fixpointY_code :
    encode fixpointY = fixpointYBits ∧ decode fixpointYBits = some fixpointY ∧ Closed fixpointY ∧
      fixpointYBits.length = 25 := by decide +kernel

theorem freeIndex_code :
    encode freeIndex = freeIndexBits ∧ decode freeIndexBits = some freeIndex ∧
      ¬ Closed freeIndex ∧ ¬ WellScoped 2 freeIndex ∧ WellScoped 3 freeIndex := by decide +kernel

theorem dagstuhlInterpreter_code :
    encode dagstuhlInterpreter = dagstuhlInterpreterBits ∧
      decode dagstuhlInterpreterBits = some dagstuhlInterpreter ∧ Closed dagstuhlInterpreter ∧
      dagstuhlInterpreterBits.length = 210 := by decide +kernel

theorem dagstuhlUniversal_code :
    encode dagstuhlUniversal = dagstuhlUniversalBits ∧
      decode dagstuhlUniversalBits = some dagstuhlUniversal ∧ Closed dagstuhlUniversal ∧
      dagstuhlUniversalBits.length = 236 := by decide +kernel

theorem revisedInterpreter_code :
    encode revisedInterpreter = revisedInterpreterBits ∧
      decode revisedInterpreterBits = some revisedInterpreter ∧ Closed revisedInterpreter ∧
      revisedInterpreterBits.length = 206 := by decide +kernel

theorem revisedUniversal_code :
    encode revisedUniversal = revisedUniversalBits ∧
      decode revisedUniversalBits = some revisedUniversal ∧ Closed revisedUniversal ∧
      revisedUniversalBits.length = 232 := by decide +kernel

end Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples

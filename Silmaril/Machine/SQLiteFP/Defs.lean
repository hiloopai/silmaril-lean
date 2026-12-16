module

public import Silmaril.Machine.MachineIR.Plan.Scalar.Defs

public section
namespace Silmaril.Machine.SQLiteFP

export Silmaril.Machine.MachineIR.Plan.Scalar
  (Delta Delta.mk Delta.xmm Delta.gpr Delta.flags Delta.mxcsr Delta.memory Delta.apply guarded
   reading LaneArg LaneArg.operand LaneArg.pc LaneArg.read LaneUse LaneUse.zeroUpper LaneUse.merge
   LaneUse.arith LaneUse.sqrt LaneUse.convert LaneUse.round LaneUse.mask LaneUse.flags
   LaneUse.integer mergeLane LaneUse.delta Formula Formula.lane Formula.fromInt Formula.copy
   Formula.toX Formula.fromX Formula.logic Formula.store Formula.loadControl Formula.storeControl
   Formula.delta Summary Summary.mk Summary.size Summary.rhs Summary.eval scalar relative
   summarize? backend resume)

end Silmaril.Machine.SQLiteFP

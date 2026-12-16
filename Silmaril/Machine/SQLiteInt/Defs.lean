module

public import Silmaril.Machine.MachineIR.Plan.Integer.Defs

public section
namespace Silmaril.Machine.SQLiteInt

export Silmaril.Machine.MachineIR.Plan.Integer
  (Core Summary Summary.seq Summary.eval Builder Builder.withLength finish read8 read16 alu8 test8 move8
   extend8 alu16 shift shift16 rotate8 carry carry8 carryR bt bitReg bitMem doubleShift small
   lockOr advance string ext8 ext9 integer baseInt summarize covered backend stackOr stackPlan)

abbrev Plan := MachineIR.Plan.Integer.Effect

namespace Plan

export Silmaril.Machine.MachineIR.Plan.Integer.Effect (done stop load store locked)

abbrev run (p : Plan) := MachineIR.Plan.Integer.Effect.run p
abbrev bind (p : Plan) (f : Summary) : Plan := MachineIR.Plan.Integer.Effect.bind p f

end Plan
end Silmaril.Machine.SQLiteInt

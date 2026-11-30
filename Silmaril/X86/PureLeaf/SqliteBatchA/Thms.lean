module

public import Silmaril.X86.PureLeaf.SqliteBatchA.Defs
import Silmaril.Proofs.X86.PureLeaf.SqliteBatchA.Sound

public section

namespace Silmaril.X86.PureLeaf.SqliteBatchA

/-- The 32-bit program result agrees with the mathematical C result
throughout the source input domain. -/
theorem result_eq_sourceValue (t : Target) (x : BitVec 32) (h : t.domain x) :
    (t.program.result x).toInt = t.sourceValue x :=
  Proofs.X86.PureLeaf.SqliteBatchA.result_eq_sourceValue t x h

/-- The exact decoded symbol runs to its first return with the C result and
the modeled SysV AMD64 frame. -/
theorem check_sound {f : FunctionObject} {t : Target} (h : check f t = true) :
    Correct f t :=
  Proofs.X86.PureLeaf.SqliteBatchA.check_sound h

end Silmaril.X86.PureLeaf.SqliteBatchA

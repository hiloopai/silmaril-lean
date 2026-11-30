module

public import Silmaril.X86.PureLeaf.Thms

@[expose] public section

namespace Silmaril.Tools.SqlitePure

open Silmaril.X86.Ext (Cond subFlagsN)

/-- Result of sqlite3_setlk_timeout with both feature macros absent. -/
def timeoutResult (ms : BitVec 32) : BitVec 32 :=
  if ms.toInt < -1 then 25 else 0

theorem timeout_cmp_ge (ms : BitVec 32) :
    Cond.ge.eval (subFlagsN ms 0xffffffff#32) =
      some (!(decide (ms.toInt < -1))) := by
  rw [Silmaril.X86.Ext.eval_subFlagsN]
  simp only [Cond.afterCmp, BitVec.slt_eq_decide]
  rfl

example : timeoutResult 0x80000000 = 25 := by decide +kernel
example : timeoutResult 0xfffffffe = 25 := by decide +kernel
example : timeoutResult 0xffffffff = 0 := by decide +kernel
example : timeoutResult 0x7fffffff = 0 := by decide +kernel

end Silmaril.Tools.SqlitePure

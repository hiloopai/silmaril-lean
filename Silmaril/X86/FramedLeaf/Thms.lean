module

public import Silmaril.X86.FramedLeaf.Contract.Defs
import Silmaril.Proofs.X86.FramedLeaf.Sound

public section

namespace Silmaril.X86.FramedLeaf

open Silmaril.X86.PureLeaf (FunctionObject RegisterOp FirstReturn evalRegisterOps)
open Silmaril.X86.MemEvent (Event)

/-- Acceptance links the decoded instructions to the prologue, the IR and the
epilogue, consuming the whole function suffix. -/
theorem check_relates {f : FunctionObject} {ops : List RegisterOp} (h : check f ops = true) :
    ∃ code, Ext.decodeAll f.body.length f.body = some code ∧ Relates code ops :=
  Proofs.X86.FramedLeaf.check_relates h

/-- The prologue, every accepted operation and the epilogue execute to the first
return with exactly the frame-slot store and load as data accesses before it,
and the full ABI state at return. -/
theorem check_sound {f : FunctionObject} {ops : List RegisterOp} (h : check f ops = true) :
    Correct f ops :=
  Proofs.X86.FramedLeaf.check_sound h

/-- An access trace is a run of retirements followed by the return to the exit. -/
theorem AccessReturn.returns {exit : Word} {slot : Nat} {events : List (List Event)}
    {m final : MState} (trace : AccessReturn exit slot events m final) :
    Ext.Returns exit m final :=
  Proofs.X86.FramedLeaf.accessReturn_returns trace

/-- A register-only `PureLeaf` trace is an access trace with no data access
before the return. -/
theorem AccessReturn.ofFirstReturn {exit : Word} {slot n : Nat} {m final : MState}
    (trace : FirstReturn exit slot n m final) :
    AccessReturn exit slot (List.replicate n []) m final :=
  Proofs.X86.FramedLeaf.accessReturn_of_firstReturn trace

/-- Forget the trace, keeping termination, the i32 result, the restored RBP and
memory that changed only in the frame slot. The result is read from the
registers that the body starts from, where RSP and RBP address the frame slot. -/
theorem Correct.result {f : FunctionObject} {ops : List RegisterOp}
    {result : State → BitVec 32} (h : Correct f ops)
    (value : ∀ s, ((evalRegisterOps ops (enter s)).read .rax).setWidth 32 = result s) :
    ResultCorrect f result :=
  Proofs.X86.FramedLeaf.correct_result h value

end Silmaril.X86.FramedLeaf

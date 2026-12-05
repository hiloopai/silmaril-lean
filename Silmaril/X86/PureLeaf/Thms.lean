module

public import Silmaril.X86.PureLeaf.Contract.Defs
import Silmaril.Proofs.X86.PureLeaf.Sound

public section

namespace Silmaril.X86.PureLeaf

/-- Acceptance links every decoded instruction to the IR and its final return. -/
theorem check_relates {f : FunctionObject} {p : Program} (h : check f p = true) :
    ∃ code, Ext.decodeAll f.body.length f.body = some code ∧ Relates code p.ops :=
  Proofs.X86.PureLeaf.check_relates h

/-- The body executes to its first return with the IR result, full ABI state
and precisely one data read of the entry return slot. -/
theorem check_sound {f : FunctionObject} {p : Program} (h : check f p = true) :
    Correct f p :=
  Proofs.X86.PureLeaf.check_sound h

theorem check_registers_relates {f : FunctionObject} {ops : List RegisterOp}
    (h : checkRegisters f ops = true) :
    ∃ code, Ext.decodeAll f.body.length f.body = some code ∧ RegisterRelates false code ops :=
  Proofs.X86.PureLeaf.check_registers_relates h

/-- Execute every accepted register operation with its full modeled effect. -/
theorem check_registers_sound {f : FunctionObject} {ops : List RegisterOp}
    (h : checkRegisters f ops = true) : RegisterCorrect f ops :=
  Proofs.X86.PureLeaf.check_registers_sound h

theorem RegisterCorrect.result {f : FunctionObject} {ops : List RegisterOp}
    {result : State → BitVec 32} (h : RegisterCorrect f ops)
    (value : ∀ s, ((evalRegisterOps ops s).read .rax).setWidth 32 = result s) :
    ResultCorrect f result :=
  Proofs.X86.PureLeaf.register_result h value

/-! ## Register simulation

The per-instruction facts behind `check_registers_sound`, for certificates that
place register operations inside a larger instruction sequence. -/

/-- A registered instruction form retires with its operation's register and flag
effect, no data access and unchanged memory. Selection reads conditions that an
earlier live CMP defined. -/
theorem RegisterOp.exec_of_mem {i : Ext.Instr} {op : RegisterOp} {known : Bool}
    (h : i ∈ op.instructions) (allowed : op.allowed known = true) (m : MState)
    (ready : known = true → ∀ c : Ext.Cond, (c.eval m.core.flags).isSome = true) :
    i ≠ .ret ∧ MemEvent.extAccesses i m.core i.length = [] ∧
      Ext.exec i m.core m.memory =
        .ok { op.eval m.core with rip := m.core.rip + BitVec.ofNat 64 i.length } m.memory :=
  Proofs.X86.PureLeaf.stepOp h allowed m ready

/-- An operation preserves the CMP readiness that `cmpAfter` tracks. -/
theorem RegisterOp.eval_cmpAfter (op : RegisterOp) (known : Bool) (s : State)
    (ready : known = true → ∀ c : Ext.Cond, (c.eval s.flags).isSome = true) :
    op.cmpAfter known = true → ∀ c : Ext.Cond, (c.eval (op.eval s).flags).isSome = true :=
  Proofs.X86.PureLeaf.eval_cmpReady op known s ready

/-- No operation writes RSP. -/
theorem RegisterOp.eval_read_rsp (op : RegisterOp) (s : State) :
    (op.eval s).read .rsp = s.read .rsp :=
  Proofs.X86.PureLeaf.read_rsp op s

/-- Operations neither read nor write RIP. -/
theorem evalRegisterOps_with_rip (ops : List RegisterOp) (s : State) (rip : Word) :
    evalRegisterOps ops { s with rip := rip } = { evalRegisterOps ops s with rip := rip } :=
  Proofs.X86.PureLeaf.eval_with_rip ops s rip

/-- The return value is independent of incoming flags, including undefined flags. -/
theorem Program.eval_result (p : Program) (arg : BitVec 32) (flags : Flags) :
    (p.eval arg flags).rax.setWidth 32 = p.result arg :=
  Proofs.X86.PureLeaf.eval_result p arg flags

/-- Forget the per-instruction fetch and data-access trace, yielding an `Ext.Returns` run. -/
theorem FirstReturn.returns {exit : Word} {slot n : Nat} {m final : MState}
    (trace : FirstReturn exit slot n m final) : Ext.Returns exit m final :=
  Proofs.X86.PureLeaf.firstReturn_returns trace

/-- Forget the trace and ABI frame, retaining termination, result and memory. -/
theorem Correct.observational {f : FunctionObject} {p : Program} (h : Correct f p) :
    Observational f p :=
  Proofs.X86.PureLeaf.observational h

end Silmaril.X86.PureLeaf

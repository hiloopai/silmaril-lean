module

public import Silmaril.Machine.MachineIR.Iter
import Silmaril.Proofs.Machine.MachineIR.Iter
import Silmaril.Proofs.Machine.MachineIR.Legacy
import Silmaril.Proofs.Machine.MachineIR.Sound
import Silmaril.Proofs.Machine.MachineIR.LambdaSSA

/-! Translation and execution theorems for the sequential MachineIR dialect.
All state equalities include memory, RFLAGS, the XMM file and MXCSR. -/

public section
namespace Silmaril.Machine.MachineIR
open Silmaril.X86

/-- After any successfully executed prefix, the remaining statements and
outputs are checked against the actual number of defined result slots. -/
theorem scope_suffix {b : Bir9.Block} (done todo : List Bir9.Stmt) (a t : Bir9.Env)
    (hw : Scope.check b (done ++ todo) a.vals.length = true)
    (hr : Bir9.runStmts done a = .ok t) : Scope.check b todo t.vals.length = true :=
  Proofs.Machine.MachineIR.scope_suffix done todo a t hw hr

theorem lower_sound (i : Source) (n : Nat) (s : State) :
    (lower i n).eval s = i.exec n s :=
  Proofs.Machine.MachineIR.lower_sound i n s

/-- Acceptance implies whole-slice decoding, semantic equality for every
input (including stops), and independent well-formedness of any BIR result. -/
theorem validate_sound {bytes : List Byte} {op : Op} (h : validate bytes op = true) :
    ∃ i, decodeExact bytes = some i ∧
      (∀ s, op.eval s = i.exec bytes.length s) ∧
      (∀ b, op = .bir b → Scope.block b = true) :=
  Proofs.Machine.MachineIR.validate_sound h

theorem fetch_exact {s : State} {i : Source} {bs : List Byte} (h : fetch s = .ok (i, bs)) :
    decodeExact bs = some i ∧ s.memory.fetchBytes s.cpu.core.rip.toNat bs.length = some bs :=
  Proofs.Machine.MachineIR.fetch_exact h

theorem checkedStep_sound {code : Code} {s : State} {out : Result}
    (h : checkedStep code s = .ok out) : sourceStep s = .ok out :=
  Proofs.Machine.MachineIR.checkedStep_sound h

/-- Any non-refused bounded run has the same result in the direct machine. -/
theorem run_sound (k : Nat) (code : Code) (s : State) {out : Result}
    (h : run (checkedStep code) k s = .ok out) : run sourceStep k s = .ok out :=
  Proofs.Machine.MachineIR.run_sound k code s h

/-- For the two listing decoders, execution also gives an independently
fetched step of the existing open x86 machine. -/
theorem integer_retirement {s t : State} {bytes : List Byte} {i : Str9FsXN.Instr}
    (loaded : s.memory.fetchBytes s.cpu.core.rip.toNat bytes.length = some bytes)
    (hd : Str9FsXN.decode bytes = some (i, bytes.length))
    (hr : (lower (.int i) bytes.length).eval s = .ok t) :
    Str9FsXN.step s.legacy = some t.legacy ∧ t.cpu.mxcsr = s.cpu.mxcsr :=
  Proofs.Machine.MachineIR.integer_retirement loaded hd hr

theorem simd_retirement {s t : State} {bytes : List Byte} {i : Sse9.Instr}
    (loaded : s.memory.fetchBytes s.cpu.core.rip.toNat bytes.length = some bytes)
    (hd : Str9FsX.decodeSseL bytes = some (i, bytes.length))
    (hr : (lower (.simd i) bytes.length).eval s = .ok t) :
    Str9FsXN.step s.legacy = some t.legacy ∧ t.cpu.mxcsr = s.cpu.mxcsr :=
  Proofs.Machine.MachineIR.simd_retirement loaded hd hr

theorem legacy_retirement (r : Row) (valid : legacyRow r = true) {s t : State}
    (loaded : s.memory.fetchBytes s.cpu.core.rip.toNat r.bytes.length = some r.bytes)
    (hr : r.op.eval s = .ok t) :
    Str9FsXN.step s.legacy = some t.legacy ∧ t.cpu.mxcsr = s.cpu.mxcsr :=
  Proofs.Machine.MachineIR.legacy_retirement r valid loaded hr

/-- A successful run of a table admitted by the independent listing decoder
is an equally long run of the existing open machine. -/
theorem run_legacy (table : Table) (valid : legacyTable table = true)
    (k : Nat) {s t : State} (hr : run (checkedStep (lookup table)) k s = .ok (.ok t)) :
    Silmaril.Machine.Execution.run Str9FsXN.step k s.legacy = some t.legacy ∧
      t.cpu.mxcsr = s.cpu.mxcsr :=
  Proofs.Machine.MachineIR.run_legacy table valid k hr

namespace SSA
open Silmaril.Isotope.LambdaSSA

theorem program_typed (table : Table) (k : Nat) (Γ : List (Silmaril.Ty Base)) :
    Tm.HasType (inputTy :: Γ) (program table k) outputTy :=
  Proofs.Machine.MachineIR.program_typed table k Γ

/-- Exact lexical semantics in any surrounding environment. The right-hand
side is executable and distinguishes refusals from machine stops. -/
theorem program_iff (table : Table) (k : Nat) (env : Semantics.Env Datum) (s : State)
    (h : env 0 = .atom (.state s)) (v : Silmaril.Isotope.Value Datum) :
    Semantics.Tm.Eval instr env (program table k) () v () ↔
      v = result (run (checkedStep (lookup table)) k s) :=
  Proofs.Machine.MachineIR.program_iff table k env s h v

end SSA

theorem Iter.program_readback (Γ : _root_.SSA.Ctx Iter.sig) (table : Table) (k : Nat) :
    Iter.readback (Iter.program Γ table k) = some (SSA.program table k) :=
  Proofs.Machine.MachineIR.program_readback Γ table k

end Silmaril.Machine.MachineIR

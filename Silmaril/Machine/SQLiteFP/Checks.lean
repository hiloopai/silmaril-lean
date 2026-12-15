module

import Silmaril.Machine.SQLiteFP.Affinity.Thms
meta import Silmaril.Machine.SQLiteFP.Affinity.Thms
import Silmaril.Machine.MachineIR.SQLite
meta import Silmaril.Machine.MachineIR.SQLite
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Kernel checks on exact instruction slices, followed by executable regressions. -/

namespace Silmaril.Machine.SQLiteFP.Checks
open MachineIR
open X86.Float (MXCSR)

/-- ADDSD at 0x12c54 in kahanBabuskaNeumaierStep. -/
example : (compile [0xf2, 0x0f, 0x58, 0xc1]).bind summarize? =
    some ⟨4, .lane .double (.operand (.reg .xmm1)) (.arith .xmm0 .add)⟩ := by decide +kernel

-- A truncated displacement and a trailing byte are refused.
example : (compile [0xf2, 0x0f, 0x10, 0x0d, 0x84]).bind summarize? = none := by decide +kernel
example : (compile (Affinity.compareRow.bytes ++ [0])).bind summarize? = none := by decide +kernel

-- Leave the integer BIR and PLT tail transfer to their existing interpreters.
example : MachineIR.SQLite.lengthTest.all (fun r => (summarize? r.2.op).isNone) = true :=
  by decide +kernel
example : summarize? MachineIR.SQLite.mutexEnter.op = none := rfl

private def table : Table := [(0x11c0c, Affinity.loadRow), (0x11c14, Affinity.compareRow)]

private def input (x : BitVec 128) (mxcsr : MXCSR) : State :=
  let core : X86.State :=
    { regs := fun _ => 123, rip := 0x11c0c, flags := ⟨none, none, none, none, none, none⟩ }
  let code := Affinity.loadRow.bytes ++ Affinity.compareRow.bytes
  let m : Process.Memory :=
    ⟨[⟨0x11c0c, 12, ⟨true, true, true⟩⟩, ⟨0xf0c98, 8, ⟨true, true, false⟩⟩], ∅⟩
  let m := (m.writeBytes 0x11c0c code).getD m
  let m := (m.writeBytes 0xf0c98 (X86.Float.le64 0xc3dfffffffffffff)).getD m
  ⟨⟨core, fun r => if r = .xmm0 then x else BitVec.allOnes 128, mxcsr⟩, m⟩

private def stopped (r : Result) (f : X86.Float.Fault) : Bool :=
  match r with
  | .error (.scalar g) => g == f
  | _ => false

private def qnan : BitVec 128 := 0x7ff8000000000001

-- A backend must not execute a valid summary over changed executable bytes.
#guard
  let s := input 0 .reset
  let m := (s.memory.writeBytes 0x11c14 [0x66, 0x0f, 0x2e, 0xc8]).getD s.memory
  match run (Rewrite.step [backend] table) 2 { s with memory := m } with
  | .error .changed => true
  | _ => false

-- A quiet NaN at COMISD sets IE and unordered ZF/PF/CF when masked.
#guard
  let s := input qnan .reset
  match Affinity.testBound 0 s with
  | .ok d =>
    let t := d.apply 12 s
    let f := t.cpu.core.flags
    t.cpu.core.rip == 0x11c18 && t.cpu.core.read .rax == 123 &&
      t.cpu.readX .xmm1 == 0xc3dfffffffffffff && t.cpu.mxcsr.bits == 0x1f81 &&
      f.carry == some true && f.parity == some true && f.zero == some true
  | _ => false

-- Pre-computation invalid, with a prior sticky precision flag.
#guard
  let s := input qnan ⟨0x1f20⟩
  match run (Rewrite.step [backend] table) 2 s with
  | .ok r => stopped r (.simd ⟨0x1f21⟩)
  | _ => false

-- A failed RIP-relative read takes precedence over the signaling comparison.
#guard
  let s := input qnan ⟨0x1f00⟩
  stopped ((relative ⟨.compare, .xmm0, 0x100⟩).eval s) .memory

-- Sign extension folds -16 and the eight-byte advance into an offset of -8.
example : (relative ⟨.load, .xmm0, 0xfffffff0⟩).rhs =
    .lane .double (.pc 0xfffffffffffffff8) (.zeroUpper .xmm0) := by decide +kernel

-- Unmasked post-computation inexact on truncation of 1.5 to i64.
#guard
  let s := input 0x3ff8000000000000 ⟨0x0f80⟩
  stopped ((scalar (.cvtToIntTrunc .double .w64 .rdx (.reg .xmm0))).eval s) (.simd ⟨0x0fa0⟩)

-- A full-width memory logic operand must be aligned even if unmapped.
#guard stopped ((scalar (.logic .and .double .xmm0 (.mem { base := .rax }))).eval
  (input 0 .reset)) .alignment

-- LDMXCSR rejects a mapped value with reserved bits set.
#guard
  let s := input 0 .reset
  let s := { s with cpu := s.cpu.writeGpr .rax 0xf0c98 }
  stopped ((scalar (.ldmxcsr { base := .rax })).eval s) .reservedMxcsr

-- Store success updates byte memory, store failure produces no successor.
#guard
  let s := input 0xface3ff0000000000000 .reset
  let p := scalar (.store .double { base := .rax } .xmm0)
  stopped (p.eval s) .memory &&
    match p.eval { s with cpu := s.cpu.writeGpr .rax 0xf0c98 } with
    | .ok t => X86.Float.loadLane .double t.memory 0xf0c98 == some 0x3ff0000000000000
    | _ => false

-- Forwarding across a write-only mapping must still report a read fault.
#guard
  let s := input 0 .reset
  let m : Process.Memory := ⟨[⟨123, 8, ⟨false, true, false⟩⟩], ∅⟩
  let a : X86.Mem := { base := .rax }
  match (scalar (.store .double a .xmm0)).eval { s with memory := m } with
  | .ok t => stopped ((scalar (.load .double .xmm1 a)).eval t) .memory
  | _ => false

end Silmaril.Machine.SQLiteFP.Checks

-- Include generated declarations and the transitive dependencies of header proofs.
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Machine.SQLiteFP).isPrefixOf mod ||
        (`Silmaril.Proofs.Machine.SQLiteFP).isPrefixOf mod do continue
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No SQLiteFP declarations found"
  logInfo m!"Audited {count} SQLiteFP declarations using {used.toList}"

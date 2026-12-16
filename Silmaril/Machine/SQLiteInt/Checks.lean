module

import Silmaril.Machine.SQLiteInt.Catalog
import Silmaril.Machine.MachineIR.SQLite
meta import Silmaril.Machine.SQLiteInt.Defs
meta import Silmaril.Machine.MachineIR.Rewrite.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Kernel checks at the translation boundary and executable regressions at
the access, flag and refetch boundaries. -/

namespace Silmaril.Machine.SQLiteInt.Checks
open MachineIR
open Silmaril.X86 (Word Byte Reg)
open Silmaril.Process (Memory)

-- The BIR examples stay with the existing backend.
example : SQLite.lengthTest.all (fun r => (summarize r.2.op).isNone) = true := by decide +kernel
example : summarize SQLite.mutexEnter.op = none := rfl
example : ((compile [0xb8, 0xb1, 0x99, 0x2e, 0]).bind summarize).isNone = true := by decide +kernel

example : (certify stackOr.op).isSome = true := rfl
example : covered [0xf3, 0xaa, 0xc3] = false := by decide +kernel

-- A concrete use of the universal rewrite at an AH test (0x11b80).
example (s : State) :
    (compile [0xf6, 0xc4, 0x10]).map (·.eval s) =
      some (.ok { s with cpu := { s.cpu with core := { s.cpu.core with
        rip := s.cpu.core.rip + 3
        flags := X86.Ext.logicFlagsN ((s.cpu.core.read .rax).extractLsb' 8 8 &&& 0x10) } } }) := by
  let op := Op.prim (.int (.base (.base (.str9 (.ext9 (.new (.testI8 (.reg (.high .rax)) 0x10))))))) 3
  rw [show compile _ = some op by decide +kernel, Option.map_some, summarize_sound (op := op) rfl]
  rfl

private def entry (regs : Reg → Word) (m : Memory) (zf : Option Bool := none) : State :=
  let c : Core := { regs, rip := 0x1000, flags := ⟨none, none, none, zf, none, none⟩ }
  ⟨⟨c, fun _ => 1, .reset⟩, m⟩

private def mapped (bytes : Nat) (writable : Bool := true) : Memory :=
  ⟨[⟨0x1000, bytes, ⟨true, writable, true⟩⟩], Memory.install ∅ 0x1000 (List.replicate bytes 0)⟩

private def observe {α : Type} (bs : List Byte) (s : State) (f : State → α) :
    Option (Except Stop α) := do
  let op ← compile bs
  let eval ← backend op
  return (eval s).map f

-- A read-only stack makes even LOCK OR with zero fault.
#guard observe stackOr.bytes (entry (fun _ => 0x1000) (mapped 8 false))
  (fun t => t.cpu.core.rip) == some (.error .memory)
#guard observe stackOr.bytes (entry (fun _ => 0x1000) (mapped 8))
  (fun t => (t.cpu.core.rip, t.cpu.core.flags.zero)) == some (.ok (0x1006, some true))

-- CMOVNE BP,[RSP+34] reads even when untaken, and before testing an undefined ZF.
private def cmov (len : Nat) (zf : Option Bool) :=
  observe [0x66, 0x0f, 0x45, 0x6c, 0x24, 0x22] (entry (fun _ => 0x1000) (mapped len) zf)
    fun t => t.cpu.core.read .rbp

#guard cmov 35 (some true) == some (.error .memory)
#guard cmov 35 none == some (.error .memory)
#guard cmov 36 none == some (.error (.flag .ne))
#guard cmov 36 (some true) == some (.ok 0x1000)
#guard cmov 36 (some false) == some (.ok 0)

-- The listing BT drops ZF. BaseInt preserves it. SBB AL requires CF.
private def sourceFlags := entry (fun _ => 0) (mapped 0) (some true)

#guard observe [0x48, 0x0f, 0xa3, 0xc2] sourceFlags (·.cpu.core.flags.zero) == some (.ok none)
#guard observe [0x48, 0x0f, 0xba, 0xe2, 0x36] sourceFlags (·.cpu.core.flags.zero) ==
  some (.ok (some true))
#guard observe [0x1c, 0xff] sourceFlags (·.cpu.core.flags.carry) == some (.error (.flag .b))

-- Memory-source ADC faults before an undefined carry can be observed.
#guard observe [0x41, 0x13, 0x6d, 0x0c] sourceFlags (·.cpu.core.rip) == some (.error .memory)
#guard observe [0x41, 0x13, 0x6d, 0x0c] (entry (fun _ => 0x1000) (mapped 16))
  (·.cpu.core.rip) == some (.error (.flag .b))

-- The register-width rotate by CL keeps the high bits of RSI.
#guard observe [0x40, 0xd2, 0xc6]
  (entry (fun | .rsi => 0x1281 | _ => 33) (mapped 0)) (·.cpu.core.read .rsi) == some (.ok 0x1203)

-- BTS on memory needs write permission even when it also reads successfully.
#guard observe [0x48, 0x0f, 0xba, 0x68, 0x30, 0x21]
  (entry (fun _ => 0x1000) (mapped 56 false)) (·.cpu.core.rip) == some (.error .memory)
#guard observe [0x48, 0x0f, 0xba, 0x68, 0x30, 0x21]
  (entry (fun _ => 0x1000) (mapped 56)) (fun t => X86.Ext.loadN t.memory 0x1030 8) ==
  some (.ok (some 0x200000000))

-- A masked count above 16 on SHLD r16 stays outside the model.
#guard
  let op := Op.prim (.baseInt (.shd .w true (.reg .rax) .rdx (.imm 17))) 5
  (backend op).map (fun f => (f sourceFlags).map (·.cpu.core.rip)) == some (.error .outsideModel)

private def stosb (dst count : Word) (steps : Nat) : Option (Except Refusal (Except Stop Word)) := do
  let bs := [0xf3, 0xaa]
  let table ← assemble 0x1000 [bs]
  let mem ← (mapped 8).writeBytes 0x1000 bs
  let c := entry (fun | .rcx => count | .rdi => dst | _ => 0x90) mem
  return (run (Rewrite.step [backend] table) steps c).map fun r => r.map (·.cpu.core.rip)

#guard stosb 0 0 1 == some (.ok (.ok 0x1002))
#guard stosb 0x1007 2 1 == some (.ok (.ok 0x1000))
#guard stosb 0x1007 2 2 == some (.ok (.error .memory))
#guard stosb 0x1000 2 2 == some (.error .changed)

-- Overlapping forward copies read the first store back on the second iteration.
#guard
  let outcome : Option Word := do
    let op ← compile [0xf3, 0x48, 0xa5]
    let p ← summarize op
    let m ← X86.Ext.storeN (mapped 24) 0x1000 8 42
    let s := entry (fun | .rcx => 2 | .rsi => 0x1000 | .rdi => 0x1008 | _ => 0) m
    let .ok t := (p.seq p).eval s | none
    X86.Ext.loadN t.memory 0x1010 8
  outcome == some 42

-- Traverse the proofs behind the public headers, including private imports.
run_cmd do
  for name in [``Plan.run_bind, ``Summary.eval_seq, ``Summary.frame, ``summarize_sound, ``source_eq,
      ``certify, ``eval_pair, ``backend_sound, ``step_eq, ``program_iff, ``covered_sound,
      ``stackOr_valid, ``stackOr_summary, ``stackOr_eval, ``rep_zero, ``rep_progress,
      ``catalog_size, ``catalog_unique, ``catalog_covered, ``catalog_sound] do
    for ax in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Machine.SQLiteInt.Checks

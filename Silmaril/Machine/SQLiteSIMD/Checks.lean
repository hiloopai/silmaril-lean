module

import Silmaril.Machine.SQLiteSIMD.Shm.Thms
meta import Silmaril.Machine.SQLiteSIMD.Shm.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Kernel checks on exact slices and executable tests of mixed execution. -/

namespace Silmaril.Machine.SQLiteSIMD.Checks
open MachineIR
open Silmaril.X86 (Byte Word Reg)
open Silmaril.Process (Memory)

-- PXOR at 0x11328. A different register or a memory operand is never folded.
example : fromBytes [0x66, 0x0f, 0xef, 0xc0] = some ⟨4, .clear .xmm0⟩ := by decide +kernel
example : fromBytes [0x66, 0x0f, 0xef, 0xc1] =
    some ⟨4, .vector .xmm0 .xor (.reg .xmm1)⟩ := by decide +kernel
example : fromBytes [0x66, 0x0f, 0xef] = none := by decide +kernel
example : fromBytes [0x66, 0x0f, 0xef, 0xc0, 0x90] = none := by decide +kernel

-- XORPD reads an aligned 128-bit mask from next RIP + disp32 in sqlite3AtoF.
example : fromBytes [0x66, 0x0f, 0x57, 0x05, 0xce, 0x85, 0x0d, 0x00] =
    some ⟨8, .vector .xmm0 (.logic .xor) (.packed (.rip 0xd85ce))⟩ := by decide +kernel
example (s : State) (h : s.cpu.core.rip = 0x188ca) :
    address s 8 (.rip 0xd85ce) = 0xf0ea0 := by rw [address, next, h]; decide +kernel

-- Shared examples belong to the integer lifter. Do not intercept their rows.
example : fromBytes [0x8b, 0x47, 0x18] = none := by decide +kernel
example : fromBytes [0xe9, 0x4b, 0xa5, 0xff, 0xff] = none := by decide +kernel
example : fromBytes [0xb8, 0xb1, 0x99, 0x2e, 0x00] = none := by decide +kernel

-- No reinterpretation of an unmodeled reciprocal or packed floating arithmetic.
example (d : X86.XReg) (src : X86.Features.SsePacked.Src) (n : Nat) (s : State) :
    Rewrite.select [backend] (.prim (.packed (.approx .rcpps d src)) n) s =
      .error .outsideModel := rfl
example (d : X86.XReg) (src : X86.Features.SsePacked.Src) (n : Nat) :
    summarize (.prim (.packed (.arithp .div .double d src)) n) = none := rfl

private def fixture (addr : Word) : State :=
  let regs : Reg → Word := fun r => if r = .r13 then addr - 0x12 else addr
  let core : X86.State := { regs, rip := 0x26fcd, flags := ⟨none, none, none, none, none, none⟩ }
  let xmm : X86.XReg → BitVec 128 := fun r =>
    if r = .xmm2 then 0xaabbccdd else if r = .xmm3 then 0x0ff0 else 0
  let code := Shm.shuffle.bytes ++ Shm.mask.bytes ++ Shm.store.bytes ++ [0xe9, 0x3f, 0xfe, 0xff, 0xff]
  let m : Memory := ⟨[⟨0x26fcd, code.length, ⟨true, true, true⟩⟩,
    ⟨0x2000, 4, ⟨true, true, false⟩⟩, ⟨0x3000, 4, ⟨true, false, false⟩⟩], ∅⟩
  ⟨⟨core, xmm, .reset⟩, (m.writeBytes 0x26fcd code).getD m⟩

private def runShm (addr : Word) (steps : Nat) : Except Refusal (Except Stop (Word × Option Word)) :=
  let jump := [0xe9, 0x3f, 0xfe, 0xff, 0xff]
  let table := Shm.table 0x26fcd ++ (assemble 0x26fdc [jump]).getD []
  (run (Rewrite.step [backend] table) steps (fixture addr)).map fun out =>
    out.map fun t => (t.cpu.core.rip, X86.Ext.loadN t.memory addr 4)

#guard runShm 0x2000 3 == .ok (.ok (0x26fdc, some 0x0ab00cd0))
#guard runShm 0x2001 3 == .ok (.error .memory)
#guard runShm 0x3000 3 == .ok (.error .memory)
#guard runShm 0x26fdd 4 == .error .changed

private def stopped (bs : List Byte) (s : State) (fault : Stop) : Bool :=
  (fromBytes bs).any fun q =>
    match q.eval s with
    | .error e => e == fault
    | .ok _ => false

-- MOVDQA and PADDD at 0x7236a and 0x7236e. Both addresses are
-- unmapped. At address 1 the alignment check takes precedence.
#guard stopped [0x66, 0x0f, 0x6f, 0x00] (fixture 1) .alignment
#guard stopped [0x66, 0x0f, 0x6f, 0x00] (fixture 0) .memory
#guard stopped [0x66, 0x0f, 0xfe, 0x02] (fixture 1) (.packed .generalProtection)
#guard stopped [0x66, 0x0f, 0xfe, 0x02] (fixture 0) (.packed .dataFault)
-- MOVHPS at 0x11a6d reads eight bytes, without the 16-byte alignment check.
#guard stopped [0x0f, 0x16, 0x41, 0x08] (fixture 1) (.packed .dataFault)

end Silmaril.Machine.SQLiteSIMD.Checks

-- Include proof bodies behind private imports and the certificate constructor.
run_cmd do
  for (name, _) in (← Lean.getEnv).constants.toList do
    if (`Silmaril.Machine.SQLiteSIMD).isPrefixOf name then
      for ax in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"

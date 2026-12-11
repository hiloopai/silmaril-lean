module

import Silmaril.Machine.Ghidra.Varint.Thms
meta import Silmaril.Machine.Ghidra.Varint.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Varint

-- Check both sides of every change in group count, with a nonempty caller state.
private def check (x expected : UInt64) : Bool :=
  let bytes : List UInt8 := [0, 255]
  match runLength x bytes with
  | .ok (n, state) => n == expected && n == measured x && state == bytes
  | .error _ => false

#guard check 0 1 && check 0xffffffffffffffff 10
#guard (List.range 9).all fun i =>
  let n := i + 1
  let cut := (128 ^ n : Nat).toUInt64
  check (cut - 1) n.toUInt64 && check cut (n + 1).toUInt64

-- Exercise the actual EAX increment and zero extension with carry.
#guard match (Instr.mk 16 3 ops16).step { rdi := 7, rax := 0x12345678ffffffff } with
  | .ok (.next 19 r) => r.rax == 0 && r.cf == 1 && r.zf == 1 && r.pf == 1 && r.of_ == 0
  | _ => false

-- Change only the loop shift count. The edited program still returns, but
-- now consumes eight bits after its first seven, miscounting 16384.
private def edit (pc : Nat) (ops : List Op) : List Instr :=
  code.map fun i => if i.pc = pc then { i with ops } else i

private def shifted : List Instr :=
  edit 19 (.binary .INT_AND (.u 0x6e800 4) (.k 4 8) (.k 4 63) :: ops0.drop 1)

private def probe (instructions : List Instr) (x : Nat) (fuel := budget) : Except Fault Nat :=
  (execute instructions fuel 0 { rdi := x, rax := 0xffffffff, zf := 1 }).map (·.rax)

#guard probe code 16384 matches .ok 3
#guard probe shifted 16384 matches .ok 2
#guard probe code (2^63) (budget - 1) matches .error .exhausted
#guard probe (edit 9 [.CBRANCH 31 .ZF]) 0 matches .error .badPC
#guard probe (edit 4 [.unary .COPY .RAX (.k 4 1)]) 0 matches .error .badWidth
#guard probe (edit 4 [.unary .COPY .RAX (.u 0x6e880 8)]) 0 matches .error .undefinedTemp
#guard probe (edit 32 [.LOAD_RAM .RIP .RDI, .binary .INT_ADD .RSP .RSP (.k 8 8),
  .RETURN .RIP]) 0 matches .error .unsupported

-- An application needs only the public header.
example {σ : Type} (x : UInt64) (s : σ) (high : 0x8000000000000000 ≤ x) :
    runLength x s = .ok (10, s) := by
  rw [length_eq, (measured_eq_ten_iff x).mpr high]

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``finished, ``length_eq, ``group_count, ``measured_eq_ten_iff] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end Silmaril.Machine.Ghidra.Varint

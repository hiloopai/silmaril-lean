module

import Silmaril.Machine.Ghidra.Backends.Thms
import Silmaril.Machine.Ghidra.Backends.Scalar.Thms
meta import Silmaril.Machine.Ghidra.Backends.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Backends

open Varint

-- Every marker, including the padding and both linkage packets.
#guard lengthCFG.map (·.pc) == [0, 4, 9, 11, 16, 19, 23, 25, 26, 32]
#guard lengthCFG.map (·.body.length) == [37, 1, 0, 2, 10, 37, 1, 0, 2, 0]
#guard length 0xffffffffffffffff [17, 42] matches .ok (10, [17, 42])

private def rejects (p : List Instr) (reason : Diagnostic) : Bool :=
  match lower p with
  | .ok _ => false
  | .error e => e == reason

private def edit (pc : Nat) (ops : List Op) : List Instr :=
  code.map fun i => if i.pc == pc then { i with ops } else i

#guard rejects [] .empty
#guard rejects (⟨0, 0, ops0⟩ :: code) (.layout 0 0 0)
#guard rejects (⟨0, 4, ops0⟩ :: code) (.layout 4 0 4)
#guard rejects (code.take 9) (.edge 9 32)
-- A constant false condition does not excuse a dangling taken edge.
#guard rejects (edit 9 [.CBRANCH 31 (.k 1 0)]) (.edge 9 31)
#guard rejects (edit 9 [.CBRANCH 32 .EAX]) (.invalid 9 0 .badWidth)
#guard rejects (edit 9 (ops9 ++ ops4)) (.invalid 9 0 .unsupported)
#guard rejects (edit 32 []) (.edge 32 33)
#guard rejects (edit 32 (.LOAD_RAM .RIP .RDI :: ops25.drop 1)) (.invalid 32 0 .unsupported)
#guard rejects (edit 25 (ops4 ++ ops25)) (.invalid 25 1 .unsupported)
#guard rejects (edit 4 [.unary .COPY .RAX (.k 4 1)]) (.invalid 4 0 .badWidth)
#guard rejects (edit 4 [.unary .COPY .RAX (.u 0x6e880 8)]) (.invalid 4 0 .undefinedTemp)
#guard rejects (edit 4 [.unary .COPY (.u 3 8) .RAX]) (.invalid 4 0 .badWidth)
#guard rejects (edit 4 [.unary .COPY .CF (.k 1 256)]) (.invalid 4 0 .badWidth)
#guard rejects (edit 26 [.unary .COPY (.k 8 0) .RAX]) (.invalid 26 0 .badOperand)
#guard rejects (edit 26 [.unary .COPY (.u 8 4) .EAX, .unary .COPY .RAX (.u 8 8)])
  (.invalid 26 1 .badWidth)

-- On insufficient fuel the pure model retains every completed instruction.
#guard
  let x : Regs := { rdi := 2^63 }
  let p := interpret lengthCFG 31 0 x
  (p.result matches .error .exhausted) && p.trace.length == 31 &&
    p.trace.getLast?.map (·.1) == some 23
#guard (interpret lengthCFG 1 31 { rdi := 0 }).result matches .error .badPC

run_cmd do
  for name in [``Scalar.unary_eq, ``Scalar.binary_eq, ``source_result, ``trace_eq,
      ``lower_length, ``finished, ``length_eq] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end Silmaril.Machine.Ghidra.Backends

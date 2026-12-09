module

import Silmaril.Machine.Ghidra.Backends.Codec.Thms
import Silmaril.Machine.Ghidra.Backends.Codec.Scalar.Thms
meta import Silmaril.Machine.Ghidra.Backends.Codec.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Backends.Codec

open Varint.Codec

#guard codecCFG.map (·.pc) == code.map (·.pc)
#guard (codecCFG.find? (·.pc == 207)).map (·.exit) == some (.jump 0)
#guard (codecCFG.find? (·.pc == 59)).map (·.body.length) == some 15

-- All three public observations follow from the same invocation theorem.
example (x : UInt64) (s : State) (l : Layout) :
    observe .put (interpret codecCFG .put l x s budget) = runPut x s l :=
  invoke_eq .put l x s budget

example (x : UInt64) (s : State) (l : Layout) :
    observe .helper (interpret codecCFG .helper l x s budget) = runHelper x s l :=
  invoke_eq .helper l x s budget

example (s : State) (l : Layout) :
    observe .get (interpret codecCFG .get l 0 s budget) = runGet s l :=
  invoke_eq .get l 0 s budget

-- Structural faults and well-typed edits are rejected before the layout
-- or the budget is inspected, even for an entry that cannot reach the edit.
private def rejects (pc : Nat) (ops : List Op) (reason : Fault) : Bool :=
  let p := code.map fun i => if i.pc == pc then { i with ops } else i
  match runChecked p .get { rsp := 0 } 0 {} 0 with
  | .error f => f == reason
  | .ok _ => false

#guard rejects 207 [.BRANCH 272] .badPC
#guard rejects 272 [.LOAD_RAM .RAX .RDI] .badWidth
#guard rejects 196 [.CBRANCH 248 (.u 0x2c300 1)] .undefinedTemp
#guard rejects 190 [.LOAD_RAM .RIP .RDI, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] .unsupported
#guard rejects 59 (ops59.take 6 ++ ops59.drop 7) .profileMismatch
#guard runChecked code .put {} 129 { base := 17 } matches .error (.bounds .store 16 1)
#guard runChecked code .get {} 0 {} matches .error (.uninitialized 16)
#guard runChecked code .get { rsp := 0 } 0 {} 0 matches .error .badLayout
#guard runChecked code .put {} (2^55) {} 132 matches .error .exhausted

run_cmd do
  for name in [``Scalar.unary_eq, ``Scalar.binary_eq, ``lower_iff, ``source_result,
      ``trace_eq, ``invoke_eq, ``runChecked_eq, ``edits_trace_eq, ``pc59] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end Silmaril.Machine.Ghidra.Backends.Codec

module

import Silmaril.Languages.Rust.ActionScript.Defs
import Silmaril.SSA.RVSDG.ActionScript.Thms
import Silmaril.SSA.RVSDG.Isomorphism.Defs
meta import Silmaril.Languages.Rust.ActionScript.Defs
meta import Silmaril.SSA.RVSDG.ActionScript.Defs

namespace Silmaril.Languages.Rust.ActionScript.Tests

open Silmaril.SSA.RVSDG
open Silmaril.SSA.RVSDG.ActionScript (runGraph run_lower run_lower_call_error)

private def addThenDouble : Program := .call (.call .addOne) (.call (.call .double) .done)
private def doubleThenAdd : Program := .call (.call .double) (.call (.call .addOne) .done)
private def withTail : Program := .call (.call .addOne) doubleThenAdd

-- Pin the state and value edges, including the returned boundary.
example : (addThenDouble.lower.nodes ⟨0, by decide⟩).inputs.addresses = [.arg 0, .arg 1] := rfl
example : (addThenDouble.lower.nodes ⟨1, by decide⟩).inputs.addresses = [.output 0 0, .output 0 1] := rfl
example : addThenDouble.lower.results.addresses = [.output 1 0, .output 1 1] := rfl

private def observe : Except Overflow (Tuple Val ByteState) → Overflow ⊕ (Nat × UInt8)
  | .error fault => .inl fault
  | .ok tuple => .inr (tuple.get .head, tuple.get (.tail .head))

#guard observe (run .done 5 3) == .inr (5, 3)
#guard observe (run addThenDouble 5 3) == .inr (7, 8)
#guard observe (run doubleThenAdd 5 3) == .inr (7, 7)
#guard observe (run withTail 5 127) == .inl ⟨.double, 128⟩

private abbrev Traced := ExceptT Overflow (StateM (List Import))

-- Record attempts outside Except so the trace survives a fault.
private def traceStep {ins outs : Ports (PortType Unit Unit)} (op : Opcode ins outs)
    (operands : Tuple Val ins) : Traced (Tuple Val outs) :=
  match op with
  | .call name => ExceptT.mk do
    modify (· ++ [name])
    pure (step (.call name) operands)

private def trace (program : Program) (byte : UInt8) : (Overflow ⊕ (Nat × UInt8)) × List Import :=
  let (result, attempts) := (runGraph traceStep program.lower (input 5 byte)).run []
  (observe result, attempts)

#guard trace withTail 3 == (.inr (8, 9), [.addOne, .double, .addOne])
#guard trace withTail 127 == (.inl ⟨.double, 128⟩, [.addOne, .double])

example (program : Program) (operands : Tuple Val ByteState) :
    runGraph traceStep program.lower operands = program.interpret traceStep operands :=
  run_lower traceStep program operands

example (rest : Program) (count : Nat) :
    run (.call (.call .double) rest) count 128 = .error ⟨.double, 128⟩ :=
  run_lower_call_error step (.call .double) rest (input count 128) ⟨.double, 128⟩ rfl

end Silmaril.Languages.Rust.ActionScript.Tests

module

public import Veir.Interpreter.Basic

@[expose] public section

namespace GhidraReplay

open Veir

/-- One post-state per block. Branch arguments and returns carry the same layout. -/
abbrev Trace := Array (BlockPtr × Array RuntimeValue)

/-- Fuel counts complete calls to the upstream block interpreter. The next block
and its arguments always come from VeIR. Only exhaustion returns `none`. -/
def run {ctx : WfIRContext OpCode} (fuel : Nat) (block : BlockPtr)
    (args : Array RuntimeValue) (s : InterpreterState ctx) (h : block.InBounds ctx.raw)
    (trace : Trace := #[]) : Interp (Trace × Option (InterpreterState ctx × Array RuntimeValue)) :=
  match fuel with
  | 0 => .ok (trace, none)
  | n + 1 =>
    match interpretBlock block args s h with
    | .ok (s', .return res) => .ok (trace.push (block, res), some (s', res))
    | .ok (s', .branch res next) =>
      if hi : next.InBounds ctx.raw then run n next res s' hi (trace.push (block, res))
      else .fail none
    | .fail op => .fail op
    | .ub op => .ub op

end GhidraReplay

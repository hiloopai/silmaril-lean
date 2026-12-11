module

public import Veir.Interpreter.Basic

@[expose] public section

namespace GhidraReplay.Codec
open Veir

/-- Block entries contain the values forwarded by the actual terminators.
At a new IMARK these include the preceding IMARK's post-state. -/
abbrev History := Array (BlockPtr × Array RuntimeValue)

/-- Charge only instruction entries against the caller's fuel. A separate
target bound covers dispatch and the acyclic checks within each instruction.
Hitting that bound is an interpreter failure, distinct from source exhaustion. -/
def run {ctx : WfIRContext OpCode} (marker : BlockPtr → Bool) (ticks fuel : Nat)
    (block : BlockPtr) (args : Array RuntimeValue) (s : InterpreterState ctx)
    (h : block.InBounds ctx.raw) (history : History := #[]) :
    Interp (History × Option (InterpreterState ctx × Array RuntimeValue)) :=
  match ticks with
  | 0 => .fail none
  | n + 1 =>
    let hist := history.push (block, args)
    if marker block && fuel == 0 then .ok (hist, none)
    else
      match interpretBlock block args s h with
      | .ok (s', .return res) => .ok (hist, some (s', res))
      | .ok (s', .branch res next) =>
        if hi : next.InBounds ctx.raw then
          run marker n (if marker block then fuel - 1 else fuel) next res s' hi hist
        else .fail none
      | .fail op => .fail op
      | .ub op => .ub op

end GhidraReplay.Codec

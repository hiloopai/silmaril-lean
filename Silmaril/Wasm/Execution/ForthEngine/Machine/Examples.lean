module

import Silmaril.Wasm.Execution.ForthEngine.Machine.Thms
meta import Silmaril.Wasm.Execution.ForthEngine.Machine.Spec

/-! # Resident programs, large stacks and failures -/

namespace Silmaril.Wasm.Execution.ForthEngine.Machine

private meta def w (op : Op) (imm : Cell := 0) : InstrPair := (op.tag, imm)

-- Euclid's algorithm on positive cells.
private meta def gcd : State :=
  { code := [w .dup, w .jz 6, w .swap, w .over, w .mod, w .jump 0, w .drop, w .ret]
    data := [462, 1071] }

private meta def halted (s : State) (xs : List Cell) : Bool :=
  let (t, status) := run .growing {} 256 s
  status == .halt && t.data == xs && t.code == s.code && t.ret.isEmpty

#guard halted gcd [21]
#guard (run .growing {} 0 gcd) = (gcd, .ok)
#guard halted (run .growing {} 7 gcd).1 [21]

private meta def factorial : State :=
  { code := [w .dup, w .lit 2, w .lt, w .jz 7, w .drop, w .lit 1, w .ret,
             w .dup, w .lit 1, w .sub, w .call 0, w .mul, w .ret]
    data := [10] }

#guard halted factorial [3628800]
#guard (run ⟨32, 64, 3⟩ {} 100 factorial).2 = .returnLimit

-- Restart the resident word, retaining the earlier result underneath.
#guard
  let t := (run .growing {} 256 factorial).1
  let input := (push .growing {} t 4).1
  halted (enter input 0).1 [24, 3628800]

private meta def full : State :=
  { code := List.replicate 4095 (w .halt), data := List.replicate 4095 0 }

private meta def fixed : Env := { need := space 1 (fun _ => false) }
private meta def more : Env := { need := space 1 (· == 1) }

#guard fixed.need 4095
#guard push .growing fixed full 42 = (full, .allocation)
#guard append .growing fixed full (w .ret) = (full, .allocation)
#guard (append ⟨4095, 4095, 0⟩ more full (w .ret)).2 = .codeLimit
#guard (push .growing more full 42).1.data.length = 4096
#guard
  let t := (append .growing more full (w .lit (-1))).1
  let s := (enter t 4095).1
  let u := (step .growing more s).1
  peek u 0 == 0xffffffff && peek u 4096 == -1

private meta def one (op : Op) (xs : List Cell) : State :=
  { code := [w op 99], data := xs }

private meta def fails (s : State) (e : Status) : Bool :=
  step .growing {} s == (s, e)

#guard fails (one .jz []) .underflow
#guard fails (one .jz [0]) .badPC
#guard (step .growing {} (one .jz [1])).2 = .ok
#guard fails (one .div [0, 3]) .divZero
#guard fails (one .div [-1, 0x80000000]) .divOverflow
#guard (step .growing {} (one .mod [-1, 0x80000000])).1.data = [0]
#guard fails (one .builtin []) .unavailable
#guard fails { code := [(22, 0)] } .badOp
#guard fails { code := [w .ret], ret := [1] } .badPC

private meta def word : Env where
  arity _ := some (2, 3)
  invoke _ args q := ⟨List.replicate q (args.headD 0), List.length_replicate⟩

private meta def input := one .builtin [20, 10, 5]

#guard openStep .growing word input = .external ⟨99, [10, 20], 3, [5]⟩
#guard (step .growing word input).1.data = [10, 10, 10, 5]
#guard step ⟨1, 3, 1⟩ word input = (input, .dataLimit)
#guard openStep .growing word (one .builtin [1]) = .done (one .builtin [1], .underflow)
#guard (commit input ⟨99, [10, 20], 3, [5]⟩ [7, 8, 9]).data = [9, 8, 7, 5]

-- A trap carries the new provider state and the pages reserved before invocation.
example {provider : Provider Nat Unit} {c : Config Nat} {req : Request}
    (h : provider c.world req.id req.args (c.world + 1) .trap) :
    Handles provider c (.external req)
      ⟨c.state, (Action.external req).pagesAfter c.pages, c.world + 1⟩ .trap := .trap h

end Silmaril.Wasm.Execution.ForthEngine.Machine

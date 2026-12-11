module

meta import Silmaril.Calculi.Forth.Concrete.Defs

/-! # Executable Forth regressions -/

namespace Silmaril.Calculi.Forth

open Concrete

-- A literal and a call can have the same spelling. Only the latter runs the body.
private meta def symbolic : Machine String String StackOp :=
  ⟨fun n => lookup n [("x", [.prim .dup])], StackOp.apply, (· != "")⟩

#guard (symbolic.run 5 ⟨[.lit "x", .call "x"], [], []⟩).bind Except.toOption = some ["x", "x"]
#guard match symbolic.run 1 ⟨[.call "absent"], [], []⟩ with
  | some (.error .unknown) => true
  | _ => false

-- The head of the list is the top. Every step, including the final halt, costs one.
#guard interpret "" 0 = .timeout
#guard interpret "" 1 [7] = .ok [7]
#guard interpret ": square DUP * ;\n6\tsquare" 5 = .timeout
#guard interpret ": square DUP * ;\n6\tsquare" 6 = .ok [36]
#guard interpret "1 2 3 ROT" 5 = .ok [1, 3, 2]
#guard interpret "1 2 OVER SWAP" 5 = .ok [2, 1, 1]
#guard interpret "1 2 TUCK NIP" 5 = .ok [2, 2]
#guard interpret "2DUP 2DROP" 3 [10, 20, 30] = .ok [10, 20, 30]
#guard interpret "-7 2 / 3 - 0 <" 8 = .ok [-1]

-- Earlier callers keep their addresses. A redefinition sees the old binding.
#guard interpret ": x 10 ; : y x ; x : x x 1 + ; y x" 32 = .ok [11, 10, 10]
#guard interpret ": dup DUP + ; 3 dup" 8 = .ok [6]
#guard interpret ": noop ; noop" 3 [9] = .ok [9]

private meta def factorial := ": fact dup 0= if drop 1 else dup 1 - recurse * then ; 5 fact"

#guard interpret factorial 128 = .ok [120]
#guard interpret ": loop recurse ; loop" 128 = .timeout
#guard interpret ": f if if 7 else 8 then then ; 0 f 0 2 f 1 -1 f" 64 = .ok [7, 8]
#guard interpret ": f if 1 0 / else 9 then ; 0 f" 16 = .ok [9]

#guard interpret "1 SWAP" 2 = .fault .underflow
#guard interpret ": f if 1 then ; f" 2 = .fault .underflow
#guard interpret "8 0 /" 3 = .fault .invalidOperand
#guard interpret "nope" 0 = .parseError (.unknown "nope")
#guard interpret ": f f ;" 8 = .parseError (.unknown "f")
#guard interpret ": f 1" 8 = .parseError (.missingEnd ";")
#guard interpret ": f if 1 ;" 8 = .parseError (.missingEnd "then")
#guard interpret ": f if else else then ;" 8 = .parseError (.unexpected "else")
#guard interpret ": a : b ; ;" 8 = .parseError (.unexpected ":")
#guard interpret "recurse" 8 = .parseError (.unexpected "recurse")
#guard interpret ":" 8 = .parseError .missingName
#guard interpret ": 7 ;" 8 = .parseError (.invalidName "7")

end Silmaril.Calculi.Forth

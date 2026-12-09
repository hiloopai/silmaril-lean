module

import Silmaril.Wasm.Wax.Full.LexInt.Thms
meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.LexInt.Defs

/-! # Representative cases for the `INT` step

Kernel-checked instances of `step_int`/`step_nat` on concrete sources, and executable `#guard`
evidence (interpreter, not kernel) of the production `lex` on positive and boundary inputs:
where `IntStop` fails (`.`, `e`, `_`, `x`) the lexer indeed produces a different token. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- A source given by its scalars (offsets are the scalar indices). -/
def src (cs : List Char) : LexSource := ⟨cs.toArray, (List.range cs.length).toArray, cs.length⟩

-- Kernel: `7;` at index 0.
example : Lex.step (src ['7', ';']) 0 =
    .ok (some ⟨.int "7", (src ['7', ';']).loc 0 1⟩, 1) :=
  step_int (pre := []) (ds := ['7']) (c := ';') (post := []) ⟨by simp, by decide⟩ (by decide) rfl

-- Kernel: `2147483648` after `    -`, before a newline, through `toString`.
example := step_nat (src := src ("    -".toList ++ (toString 2147483648).toList ++ ['\n']))
  (pre := "    -".toList) (c := '\n') (post := []) 2147483648 (by decide) rfl

-- Kernel: a letter ends the run (`7a` is `INT 7` then an identifier).
example : Lex.step (src ['7', 'a']) 0 = .ok (some ⟨.int "7", (src ['7', 'a']).loc 0 1⟩, 1) :=
  step_int (pre := []) (ds := ['7']) (c := 'a') (post := []) ⟨by simp, by decide⟩ (by decide) rfl

/-! Executable evidence on the production `lex` (interpreter). -/

def toks (s : String) : Option (List Token) := (lex s.toUTF8).toOption.map (·.toList.map (·.tok))

#guard toks "0;" == some [.int "0", .semi, .eof]
#guard toks "2147483648\n" == some [.int "2147483648", .eof]
#guard toks "(7)" == some [.lparen, .int "7", .rparen, .eof]
#guard toks "-7;" == some [.minus, .int "7", .semi, .eof]
#guard toks "7a" == some [.int "7", .ident "a", .eof]
-- Boundary: where `IntStop` fails, the run continues or another rule wins.
#guard toks "7.5" == some [.float "7.5", .eof]
#guard toks "7e3" == some [.float "7e3", .eof]
#guard toks "7_8" == some [.int "7_8", .eof]
#guard toks "0x1F" == some [.int "0x1F", .eof]
-- `IntStop` is decidable and rejects exactly those scalars.
#guard decide (IntStop ';') && decide (IntStop ' ') && decide (IntStop '\n') && decide (IntStop ')')
#guard !decide (IntStop '.') && !decide (IntStop 'e') && !decide (IntStop '_') &&
  !decide (IntStop 'x') && !decide (IntStop '5')

end Silmaril.Wasm.Wax.Full.LexInt.Tests

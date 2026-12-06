module

import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # `constToks` against the production lexer (executable evidence)

`#guard` runs in the interpreter, not the kernel: these check that `constToks` is the production
`lex` of `Decompile.Param.constText b` for representative literals (zero, small, large, both
extremes, negative, and every digit count from 1 to 10 in both signs), and that the prefix text
is exactly the template's. The kernel equation is a separate theorem. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `constToks` at the sign and magnitude of `b`. -/
def expected (b : BitVec 32) : Array LToken :=
  constToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)

def lexEq (b : BitVec 32) : Bool :=
  match lex (constText b).toUTF8 with
  | .ok ts => ts == expected b
  | .error _ => false

#guard lexEq 0
#guard lexEq 7
#guard lexEq 1234
#guard lexEq 2147483647
#guard lexEq (-1)
#guard lexEq (-5)
#guard lexEq (-2147483648)
-- every digit count from 1 to 10, both signs
#guard [0, 42, 999, 1000, 65535, 100000, 9999999, 12345678, 123456789, 2147483647].all
  fun n => lexEq (BitVec.ofNat 32 n) && (n == 0 || lexEq (-(BitVec.ofNat 32 n)))
#guard constText 7 = constPrefixText ++ "7" ++ constSuffixText
#guard constText (-5) = constPrefixText ++ "-5" ++ constSuffixText
#guard constPrefixText.length = 69
#guard constPrefixToks.length = 24

end Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Tests

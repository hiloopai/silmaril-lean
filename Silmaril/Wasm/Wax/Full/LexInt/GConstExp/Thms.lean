module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstExpLex

/-! # The production `lex` of the exported constant-global template

For every `b : BitVec 32` and every export name `n`, the production `lex` of
`Decompile.Param.gConstExpText b n` is exactly the located token stream
`Decompile.Param.gConstExpToks`:
* the 13-token head, `type t_0 = fn() -> i32;` then `#[export =`;
* the rendered string literal of `n` (`expLit n`, escapes included) as one `STRING` token of
  any length, then `]` and `const g_0: i32 =`;
* an optional `-`, `INT (toString |b|)`, and the `"run"` function tail, at offsets shifted by
  `expLitLen n`.

The chunk-step lemmas are those of `LexInt.GConst`; the string literal is one production
`stringLit` step. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **The token stream of the exported constant-global template**, for every name. -/
theorem lex_gConstExpText (b : BitVec 32) (n : String) :
    lex (Decompile.Param.gConstExpText b n).toUTF8 =
      .ok (Decompile.Param.gConstExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs)) :=
  Proofs.Wasm.Wax.Full.LexInt.GConstExpLex.lex_gConstExpText b n

end Silmaril.Wasm.Wax.Full.LexInt

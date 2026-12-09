module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstI64ExpLex

/-! # The production `lex` of the exported `i64` constant-global template

For every `b : BitVec 64` and every export name `n`, the production `lex` of
`Decompile.Param.gConstI64ExpText b n` is exactly the located token stream
`Decompile.Param.gConstI64ExpToks`:
* the 13-token head, `type t_0 = fn() -> i64;` then `#[export =`;
* the rendered string literal of `n` (`expLit n`, escapes included) as one `STRING` token of
  any length, then `]` and `const g_0: i64 =`;
* an optional `-`, `INT (toString |b|)` (up to 19 digits), and the `"run"` function tail, at
  offsets shifted by `expLitLen n`.

The `i64` companion of `lex_gConstExpText` (`LexInt.GConstExp`, #9889). The chunk-step lemmas
are those of `LexInt.GConst`, the suffix is `LexInt.GConstI64`'s, and the string literal is one
production `stringLit` step. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **The token stream of the exported `i64` constant-global template**, for every name. -/
theorem lex_gConstI64ExpText (b : BitVec 64) (n : String) :
    lex (Decompile.Param.gConstI64ExpText b n).toUTF8 =
      .ok (Decompile.Param.gConstI64ExpToks n (decide (b.toInt < 0))
        (toString b.toInt.natAbs)) :=
  Proofs.Wasm.Wax.Full.LexInt.GConstI64ExpLex.lex_gConstI64ExpText b n

end Silmaril.Wasm.Wax.Full.LexInt

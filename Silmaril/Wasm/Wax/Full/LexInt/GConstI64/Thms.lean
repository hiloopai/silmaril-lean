module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstI64Lex

/-! # The production `lex` of the immutable `i64` constant-global template

For every `b : BitVec 64`, the production `lex` of `Decompile.Param.gConstI64Text b` is exactly
the located token stream `Decompile.Param.gConstI64Toks` (`GlobalConstI64`):
* the fixed 14-token prefix through `const g_0: i64 =`;
* an optional `-` at `[41, 42)`, then `INT (toString |b|)`, up to 19 digits;
* the tail `;`, `#[export = "run"]`, `fn f_0: t_0() -> i64 {`, `g_0`, `;`, `}` and `eof`.

The `i64` companion of `lex_gConstText` (`LexInt.GConst`, #8931), with the same chain of
production `Lex.step`s; the chunk-step lemmas are shared. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **The token stream of the `i64` constant-global template**, for every `i64` constant. -/
theorem lex_gConstI64Text (b : BitVec 64) :
    lex (Decompile.Param.gConstI64Text b).toUTF8 =
      .ok (Decompile.Param.gConstI64Toks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) :=
  Proofs.Wasm.Wax.Full.LexInt.GConstI64Lex.lex_gConstI64Text b

end Silmaril.Wasm.Wax.Full.LexInt

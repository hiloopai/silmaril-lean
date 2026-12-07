module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstLex

/-! # The production `lex` of the immutable `i32` constant-global template

For every `b : BitVec 32`, the production `lex` of `Decompile.Param.gConstText b` is exactly the
shared located token stream `Decompile.Param.gConstToks` (both from `GlobalConstSource`, #8925):
* the fixed 14-token prefix through `const g_0: i32 =`;
* an optional `-` at `[41, 42)`, then `INT (toString |b|)`;
* the tail `;`, `#[export = "run"]`, `fn f_0: t_0() -> i32 {`, `g_0`, `;`, `}` and `eof`, with byte
  locations.

The proof is a chain of production `Lex.step`s through `LexInt.Steps`, as for `lex_constText`.
The chunk-step lemmas work at any offset, so the steps after the literal are the same lemmas
shifted by the literal's length. Decoding is ASCII, so offsets equal indices.

`lexGConst` discharges the lexer interface `Task.lexGConst b` of `GlobalConstSource`, for every
`b`. This is a lexer theorem only: it says nothing about parsing, rendering or lowering, and it
does not restate the shared text or token definitions.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **The token stream of the constant-global template**, for every `i32` constant. -/
theorem lex_gConstText (b : BitVec 32) :
    lex (Decompile.Param.gConstText b).toUTF8 =
      .ok (Decompile.Param.gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) :=
  Proofs.Wasm.Wax.Full.LexInt.GConstLex.lex_gConstText b

/-- The lexer interface of `GlobalConstSource`, discharged for every `i32` constant. -/
theorem lexGConst (b : BitVec 32) : Decompile.Param.Task.lexGConst b :=
  lex_gConstText b

end Silmaril.Wasm.Wax.Full.LexInt

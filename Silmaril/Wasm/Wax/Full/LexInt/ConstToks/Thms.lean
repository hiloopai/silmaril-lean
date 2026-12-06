module

public import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex

/-! # The production `lex` of the exported `i32` constant template

For every `b : BitVec 32`, the production `lex` of the decompiler's rendered template
`Decompile.Param.constText b` (#8568) is exactly the located token stream `constToks`: the fixed
24-token prefix, an optional `-` at `[69, 70)`, `INT (toString |b|)` and the `;`, `}`, `eof`
tail, with byte locations.

The proof is a chain of production `Lex.step`s. Each step is proved by a lemma of
`Proofs/…/LexInt/Steps.lean` (fixed spellings, identifiers, space runs, newlines, a string
literal, end of input) whose longest-match competitors are bounded through `best_of_split`; the
spelling-specific conditions (no longer fixed spelling starts with the token and its follower;
the identifier rule's length) are decided at each use. The literal is `LexInt.step_int` with
stop scalar `;`. Decoding is ASCII, so offsets equal indices. No locality assumption is made.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **The token stream of the template**, for every `i32` constant. -/
theorem lex_constText (b : BitVec 32) :
    lex (Decompile.Param.constText b).toUTF8 =
      .ok (constToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) :=
  Proofs.Wasm.Wax.Full.LexInt.ConstLex.lex_constText b

/-- The same for an explicit sign and magnitude: `constPrefixText ++ [-]digits ++
constSuffixText`. -/
theorem lex_lit (neg : Bool) (n : Nat) :
    lex (String.ofList (constPrefixText.toList ++
      ((if neg then ['-'] else []) ++ (toString n).toList) ++ constSuffixText.toList)).toUTF8 =
      .ok (constToks neg (toString n)) :=
  Proofs.Wasm.Wax.Full.LexInt.ConstLex.lex_lit neg n

end Silmaril.Wasm.Wax.Full.LexInt

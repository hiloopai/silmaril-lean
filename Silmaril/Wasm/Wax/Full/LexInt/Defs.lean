module

public import Silmaril.Wasm.Wax.Full.Lex.Defs

@[expose] public section

/-! # Decimal `INT` tokens of the production Wax lexer: hypotheses

`DecRun ds` is a canonical decimal digit run: non-empty, every scalar a decimal digit (no `_`,
no `0x`). `IntStop c` is a scalar after which the lexer's `int` rule cannot extend the run and
no other rule (in particular `float`'s `.`/exponent forms and `0x` hex) can match longer. These are
the hypotheses of `LexInt.Thms.step_int`; they describe the production `Lex.step` exactly as
written (`Silmaril.Wasm.Wax.Full.Lex`), which is not modified.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- A canonical decimal digit run: non-empty, all `Lex.isDigit`. -/
def DecRun (ds : List Char) : Prop := ds ≠ [] ∧ ∀ d ∈ ds, Lex.isDigit d = true

/-- A scalar that ends a decimal `INT` token: not a digit, not `_` (digit separator), not `.`,
`e` or `E` (decimal float forms), not `x` (a `0x` prefix). -/
def IntStop (c : Char) : Prop :=
  Lex.isDigit c = false ∧ c ≠ '_' ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' ∧ c ≠ 'x'

instance (c : Char) : Decidable (IntStop c) := inferInstanceAs (Decidable (_ ∧ _))

end Silmaril.Wasm.Wax.Full.LexInt

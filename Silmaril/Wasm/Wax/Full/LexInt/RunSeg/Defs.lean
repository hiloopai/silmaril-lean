module

public import Silmaril.Wasm.Wax.Full.Lex.Defs

@[expose] public section

/-! # Segments of a production lexer run

`RunSeg src i j n ks` says that `n` steps of the production `Lex.run`, started at scalar `i`, reach
scalar `j` and push tokens whose kinds are `ks`, whatever the remaining fuel and accumulator. It
also records `i + n ≤ j`: every step consumes at least one scalar, which bounds the fuel a whole
`lex` needs. Locations are left free.

Segments compose (`RunSeg.seq` in `RunSeg.Thms`), so a lexer theorem for a rendered text can be
proved piece by piece and reused by other templates.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- `n` run steps from `i` reach `j` and push tokens of kinds `ks`. -/
def RunSeg (src : LexSource) (i j n : Nat) (ks : List Token) : Prop :=
  i + n ≤ j ∧ ∃ ts : List LToken, ts.map (·.tok) = ks ∧
    ∀ f acc, Lex.run src (f + n) i acc = Lex.run src f j (acc ++ ts.toArray)

end Silmaril.Wasm.Wax.Full.LexInt

module

public import Silmaril.Wasm.Wax.Full.LexInt.BoundEmpty.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundEmpty

/-! # Lex the two-parameter `run` module with an empty body

`lex_boundEmpty`: production `lex` of `boundEmptyText T` (`… -> T {}`, integer `T`) succeeds,
with token kinds `boundModKinds T []`: the two-parameter header up to `{`, then `}` and the end
of file. The header steps are those of `OpTreeModule`'s two-parameter prefix.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Lex** the two-parameter `run` module with an empty body. -/
theorem lex_boundEmpty (t : Silmaril.Wasm.IntType) :
    ∃ ts, lex (boundEmptyText t).toUTF8 = .ok ts ∧ ts.toList.map (·.tok) = boundModKinds t [] :=
  Proofs.Wasm.Wax.Full.LexInt.BoundEmpty.lex_boundEmpty t

end Silmaril.Wasm.Wax.Full.LexInt

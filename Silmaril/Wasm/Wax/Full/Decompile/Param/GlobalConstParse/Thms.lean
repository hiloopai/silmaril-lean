module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstParse

@[expose] public section

/-! # The parser boundary for the immutable `i32` constant-global module

`parseGConst` discharges `Task.parseGConst` (`GlobalConstSource`, #8925) for every literal:
production `parseTokens` on the shared token stream `gConstToks …` returns some `p` with
`SameUpToLoc p (gConstAst b)`. This covers the global-field branch
(`const g_0: i32 = <literal>;`) and the identifier body `g_0`. The token definitions are
unchanged; they stay fixed for the lexer lane.

The proof follows the constant template's `ParamParse`. It splits on the literal's sign
(`gAstPos`/`gAstNeg`), uses the kernel's definitional check of the parser on the symbolic
token stream, and turns relocation idempotence into `SameUpToLoc`.

`sourcePrefix_gConstI32_of_lex`: the production source prefix of `gConstI32 b` (decompile,
render, parse) returns a module `SameUpToLoc` `gConstAst b`. Only the lexer interface
`Task.lexGConst`, owned by the lexer lane, remains a hypothesis. There is no lowering and no
compile-back. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The parser boundary**, every literal. -/
theorem parseGConst (b : BitVec 32) : Task.parseGConst b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstParse.parseGConst b

/-- **The production source prefix**, given only the lexer interface. -/
theorem sourcePrefix_gConstI32_of_lex (b : BitVec 32) (hlex : Task.lexGConst b) :
    ∃ p, RoundTrip.sourcePrefix (gConstI32 b) = .ok p ∧ SameUpToLoc p (gConstAst b) :=
  sourcePrefix_gConstI32_of b hlex (parseGConst b)

end Silmaril.Wasm.Wax.Full.Decompile.Param

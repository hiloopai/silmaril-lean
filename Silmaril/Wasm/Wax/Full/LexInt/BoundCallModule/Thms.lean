module

public import Silmaril.Wasm.Wax.Full.LexInt.CallModule.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundCallModule

/-! # Lex the two-parameter `run` module whose body is generated flat call statements

For an integer type `T` and a non-empty list of flat generated calls, the module text is the
two-parameter header `modPrefix T` (`fn f_0: t_0(x_0: T, x_1: T) -> T {`, as for operator
trees), then `callLit c cs`, then `;\n}\n`.

`lex_boundCallModule`: production `lex` of that text succeeds. Its token kinds are
`boundModKinds T (callLitKinds c cs ++ [;])`, the token list of `BoundBodyParse`. The pieces are
the header (`OpTreeModule.seg_prefix`), the statements (`CallModule.seg_lit`) and the tail.

Scope: lexing only, for non-empty statement runs.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Lex** the two-parameter `run` module with a non-empty run of generated flat calls. -/
theorem lex_boundCallModule (t : Silmaril.Wasm.IntType) (c : FlatCall) (cs : List FlatCall) :
    ∃ ts, lex (String.ofList ((modPrefix t).toList ++ callLit c cs ++ ";\n}\n".toList)).toUTF8 =
      .ok ts ∧ ts.toList.map (·.tok) = boundModKinds t (callLitKinds c cs ++ [.semi]) :=
  Proofs.Wasm.Wax.Full.LexInt.BoundCallModule.lex_boundCallModule t c cs

end Silmaril.Wasm.Wax.Full.LexInt

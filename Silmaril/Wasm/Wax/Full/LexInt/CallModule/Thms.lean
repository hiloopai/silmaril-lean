module

public import Silmaril.Wasm.Wax.Full.LexInt.CallModule.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule

/-! # Lex a `run` module whose body is generated flat call statements

For a result type `T` (`i32`, `i64`, `f32` or `f64`) and a non-empty list of flat generated
calls `c, c', …`, the module text is
```
type t_0 = fn() -> T;
#[export = "run"]
fn f_0: t_0() -> T {
    f_j(x_k, …);
    f_j'(x_k', …);
}
```
that is, `numPrefix T ++ callLit c cs ++ ";\n}\n"`.

`lex_callModule`: production `lex` of that text succeeds. Its token kinds are
`constModKinds T (callLitKinds c cs)`: the module prefix, then each call's kinds
(`GenCall.kinds`) separated by `;`, then `;`, `}` and the end of file.

The proof composes three pieces: the module prefix (`NumModule.seg_numPrefix`), each call
(`Call.seg_gen`, before `;`), and the trivia between statements (`;`, newline, four spaces).
The whole run goes through `NumModule.lex_numModule`.

`lex_emptyModule`: with no statements the renderer prints the braces as `{}`
(`emptyModuleText T`). Production `lex` reads that text as the module prefix, `}` and the end of
file. The prefix kinds already end with `{`.

Scope: lexing only. The `x_k` are
unbound in the parameterless `run` function, so this is about the token family, not a decompiler
round trip. The render and parse composition with the statement-body module parser is separate.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **Lex** the `run` module with a non-empty run of generated flat call statements. -/
theorem lex_callModule (st : Fragment.ParseGrammar.Proofs.GL.SType) (c : FlatCall)
    (cs : List FlatCall) :
    ∃ ts, lex (String.ofList ((numPrefix st.name).toList ++ callLit c cs ++
        ";\n}\n".toList)).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = constModKinds st.name (callLitKinds c cs) :=
  Proofs.Wasm.Wax.Full.LexInt.CallModule.lex_callModule st.name
    (Proofs.Wasm.Wax.Full.LexInt.CallModule.tyNameOk_st st) c cs

/-- **Lex** the `run` module with an empty body, `fn f_0: t_0() -> T {}`. -/
theorem lex_emptyModule (st : Fragment.ParseGrammar.Proofs.GL.SType) :
    ∃ ts, lex (emptyModuleText st.name).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = numPrefixKinds st.name ++ [.rbrace, .eof] := by
  rw [Proofs.Wasm.Wax.Full.LexInt.CallModule.emptyModuleText_eq]
  exact Proofs.Wasm.Wax.Full.LexInt.CallModule.lex_emptyModule st.name
    (Proofs.Wasm.Wax.Full.LexInt.CallModule.tyNameOk_st st)

end Silmaril.Wasm.Wax.Full.LexInt

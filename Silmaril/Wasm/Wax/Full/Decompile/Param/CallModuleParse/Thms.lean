module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CallModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCallModuleParse

/-! # Render, lex and parse the `run` module with generated flat call statements

For a result type `T` (any `SType`) and any list `cs` of flat generated calls `f_j(x_k, x_k', …)`
(non-empty argument lists, `genSpec`), including the empty list, take the module
`bodyModuleAst T (cs.map (callWax ∘ genSpec))`:
```
type t_0 = fn() -> T;
#[export = "run"]
fn f_0: t_0() -> T {
    f_j(x_k, …);
    …
}
```
With no statements, the braces are printed as `{}`.

`parseString_render_emptyBody` (no statements) and `parseString_render_callsBody` (a non-empty
run `c; cs…`), together `parseString_render_callBody` (every list): production `Render.render`
prints this module, and production `parseString` reads the text back to the same module, up to
locations. That is, UTF-8 bytes,
production `lex`, then production `parseTokens`. There are no hypotheses. The pieces are:

* the render lemmas in the proof module;
* #8798's lexer theorems `lex_callModule` and `lex_emptyModule`;
* #8791's `parseTokens_callBody`, through `callStmtKinds_genSpec`.

`parseString_render_boundCalls` is the same for the two-parameter module
`boundModuleAst T (…)` (header `fn f_0: t_0(x_0: T, x_1: T) -> T`, integer `T`), for non-empty
call runs. It uses `lex_boundCallModule` and `BoundBodyParse.parseTokens_boundCalls`. There,
`x_0` and `x_1` are declared parameters, but no binding or resolution is claimed: other `x_k` and
every `f_j` stay unchecked names.

Scope: render, lex and parse of this source family, up to locations. The `x_k` and `f_j` are
generated names and are not bound in this module: function `f_0` takes no parameters, and the
callees need not exist. So this is not a name-binding, validation, decompiler round-trip,
lowering or elaboration claim. Nested calls and other argument shapes are not covered here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- The call statements' token list is #8798's lexer kinds, followed by the last `;`. -/
theorem callStmtKinds_genSpec (c : FlatCall) (cs : List FlatCall) :
    callStmtKinds ((c :: cs).map genSpec) = callLitKinds c cs ++ [.semi] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.callStmtKinds_genSpec c cs

/-- **Empty body**: render, lex and parse the `run` module with no statements, `… -> T {}`. The
`{}` closes the prefix's `{` and is followed by the end of file. -/
theorem parseString_render_emptyBody (st : SType) :
    ∃ s p, Render.render (bodyModuleAst st.full []) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = bodyModuleAst st.full [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.parseString_render_callBody st []

/-- **Non-empty body**: render, lex and parse the `run` module with the call statements
`c; cs…`. -/
theorem parseString_render_callsBody (st : SType) (c : FlatCall) (cs : List FlatCall) :
    ∃ s p, Render.render (bodyModuleAst st.full ((c :: cs).map fun c => callWax (genSpec c))) =
        .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p =
        bodyModuleAst st.full ((c :: cs).map fun c => callWax (genSpec c)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.parseString_render_callModule st c cs

/-- **Render, lex and parse** the `run` module with generated flat call statements, for every
list: the empty and non-empty cases above together. -/
theorem parseString_render_callBody (st : SType) (cs : List FlatCall) :
    ∃ s p, Render.render (bodyModuleAst st.full (cs.map fun c => callWax (genSpec c))) =
        .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = bodyModuleAst st.full (cs.map fun c => callWax (genSpec c)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.parseString_render_callBody st cs

/-- **Render, lex and parse** the two-parameter `run` module (which declares `x_0`, `x_1`) with a
non-empty run of generated flat call statements. -/
theorem parseString_render_boundCalls (t : Silmaril.Wasm.IntType) (c : FlatCall)
    (cs : List FlatCall) :
    ∃ s p, Render.render (boundModuleAst t ((c :: cs).map fun c => callWax (genSpec c))) =
        .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t ((c :: cs).map fun c => callWax (genSpec c)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.parseString_render_boundCalls t c cs

end Silmaril.Wasm.Wax.Full.Decompile.Param

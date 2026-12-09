module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundBodyParse

/-! # The two-parameter `run` module around a general statement run

The header `fn f_0: t_0(x_0: T, x_1: T) -> T` binds the parameters `x_0` and `x_1`.

* `parseTokens_boundBody`: the module (`boundModKinds T body`) parses back to
  `boundModuleAst T ws`, up to locations. It needs one assumption, `BoundStmtsFrom`: at every
  statement fuel `n ≥ d`, the body window is a `StmtSeq` whose statements relocate to `ws`. The
  minimum `d` may grow with the input, up to `64 * ts.size + 60`: that is the statement fuel at which
  the module parse reaches the body, so bodies whose cursors need size-dependent fuel (such as
  operator trees) fit. The type line `type t_0 = fn(T, T) -> T;`, export attribute, parameter
  header, braces and end of file are proved. The target AST generalizes the operator-tree module's
  (`treeAst T e = boundModuleAst T [e.wax]`). That equation alone does not show the parser covers
  tree bodies of any depth: a tree body still discharges `BoundStmtsFrom` through its own cursor.
* `parseTokens_boundCalls`: the supported flat call family, with no further hypotheses. The body
  is any list of `CallSpec` statements (no nesting), for example recursive calls
  `f_0(x_0, x_1);` over the bound parameters (`recCall`).
* `parseTokens_letRet`: a keyword-statement family over the bound parameters, with no hypotheses
  beyond the token-shape equality.
  The body is `let x_2: T = e; return x_2;` (`letRetKinds T e`) for **every** operator tree `e`
  over `x_0` and `x_1`, of any size. The operator-tree cursor needs fuel `16 * e.size + 17`. That
  fits the module's size-dependent bound because the tree's tokens are part of the input.

**Fuel and depth.** Production `parseTokens` runs `parseModule` with fuel `64 * (ts.size + 1)`.
It reaches the body at statement fuel exactly `64 * ts.size + 60` (the body's `stmtList` call
receives one more tick, `64 * ts.size + 61`). That statement fuel is where
`BoundStmtsFrom` is used. A body family is supported whenever its own minimum statement fuel `d`
satisfies `d ≤ 64 * ts.size + 60`:
* flat call statements: `d = 7`, any number of statements;
* `let x_2: T = e; return x_2;`: `d = 16 * e.size + 17`, with `e.size ≤ ts.size` because the
  tree's tokens are in `ts`. So every tree size, and with it every tree depth, is supported.

This is parsing only, at the token level. It makes no claim about name resolution, lowering or a
Wasm round trip.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem treeAst_eq_boundModuleAst (t : Silmaril.Wasm.IntType) (e : OpTree) :
    treeAst t e = boundModuleAst t [e.wax] := rfl

/-- **The two-parameter module with a statement body parses back, up to locations.** -/
theorem parseTokens_boundBody {ts : Array LToken} {t : Silmaril.Wasm.IntType} {body : List Token}
    {ws : List (Instr Loc)} {d : Nat} (hs : BoundStmtsFrom ts body ws d) (hd : d ≤ 64 * ts.size + 60)
    (h : ts.toList.map (·.tok) = boundModKinds t body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.parseTokens_boundBody hs hd h

/-- **Flat call-statement bodies under bound parameters**: any list of `CallSpec` statements, for
example `f_0(x_0, x_1); …`. This is the supported flat call family, not all calls. -/
theorem parseTokens_boundCalls {ts : Array LToken} {t : Silmaril.Wasm.IntType}
    (cs : List CallSpec) (h : ts.toList.map (·.tok) = boundModKinds t (callStmtKinds cs)) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t (cs.map callWax) :=
  parseTokens_boundBody
    (Proofs.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.boundStmts_calls cs h) (by omega) h

/-- **`let x_2: T = e; return x_2;` under the bound parameters**, for every operator tree `e`, with
no hypotheses beyond the token-shape equality. -/
theorem parseTokens_letRet {ts : Array LToken} {t : Silmaril.Wasm.IntType} (e : OpTree)
    (h : ts.toList.map (·.tok) = boundModKinds t (letRetKinds t e)) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t (letRetWax t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.parseTokens_letRet e h

end Silmaril.Wasm.Wax.Full.Decompile.Param

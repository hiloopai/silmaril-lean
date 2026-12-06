module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundBodyParse

/-! # The two-parameter `run` module around a general statement run

The header `fn f_0: t_0(x_0: T, x_1: T) -> T` binds the parameters `x_0` and `x_1`.

* `parseTokens_boundBody`: the module (`boundModKinds T body`) parses back to
  `boundModuleAst T ws`, up to locations. It needs one assumption, `BoundStmtsFrom`: at every
  fuel `n ≥ d` (`d ≤ 60`), the body window is a `StmtSeq` whose statements relocate to `ws`. The
  type line `type t_0 = fn(T, T) -> T;`, export attribute, parameter header, braces and end of
  file are proved. The target AST generalizes the operator-tree module's
  (`treeAst T e = boundModuleAst T [e.wax]`). That equation alone does not show the parser covers
  tree bodies of any depth: a tree body still discharges `BoundStmtsFrom` through its own cursor.
* `parseTokens_boundCalls`: the supported flat call family, with no further hypotheses. The body
  is any list of `CallSpec` statements (no nesting), for example recursive calls
  `f_0(x_0, x_1);` over the bound parameters (`recCall`).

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
    {ws : List (Instr Loc)} {d : Nat} (hs : BoundStmtsFrom ts body ws d) (hd60 : d ≤ 60)
    (h : ts.toList.map (·.tok) = boundModKinds t body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.parseTokens_boundBody hs hd60 h

/-- **Flat call-statement bodies under bound parameters**: any list of `CallSpec` statements, for
example `f_0(x_0, x_1); …`. This is the supported flat call family, not all calls. -/
theorem parseTokens_boundCalls {ts : Array LToken} {t : Silmaril.Wasm.IntType}
    (cs : List CallSpec) (h : ts.toList.map (·.tok) = boundModKinds t (callStmtKinds cs)) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t (cs.map callWax) :=
  parseTokens_boundBody
    (Proofs.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.boundStmts_calls cs h) (by omega) h

end Silmaril.Wasm.Wax.Full.Decompile.Param

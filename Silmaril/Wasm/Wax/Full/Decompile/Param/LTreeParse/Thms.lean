module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeParse

@[expose] public section

/-! # Production expression parse-back of operator trees over any local

`expr_ltree_kinds` is `expr_opTree_kinds` for `LTree N`, whose leaves read any local `x_k`.
Production `Parse.expr` at level `p` reads the kinds of `c` printed at `p`, up to a token that stops
it, as `LTree.wax c` up to locations. The fuel is explicit.

**Not covered:**
* that production render followed by `lex` yields `c.kinds p`;
* the statement, function field and module around the expression;
* lowering. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Expression parse-back at any location, explicit fuel.** -/
theorem expr_ltree_kinds {N : Nat} {ts : Array LToken} (c : LTree N) (n p : Nat) (u : Token)
    (r : List Token) (i : Nat)
    (h : (ts.toList.map (·.tok)).drop i = c.kinds p ++ u :: r) (hu : Stops p u) :
    ∃ x k, (Parse.expr ts (n + 16 * c.size + 16) p false).run i =
        .ok ((x, k), i + (c.kinds p).length) ∧ relocInstr Loc.dummy x = c.wax ∧
      (k = .plain ∨ k = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LTreeParse.frun_expr_tree c.size c (le_refl _) n p u r i
    h hu

end Silmaril.Wasm.Wax.Full.Decompile.Param

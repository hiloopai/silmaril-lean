module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Defs

@[expose] public section

/-! # The parameter-write subprofile of `XTrees`, for the source prefix

`pwMod t ws e` is the `XTrees` module with exactly one function, and its shape is fixed by the
definition. There are no other hypotheses:
* **name:** the function is exported as `"run"`;
* **type:** its signature is `(t, t) → t` for an integer type `t` (`i32` or `i64`), and it has
  no declared locals;
* **writes:** each write `(k, a)` is `local.set k` with `k : Fin 2`, so it writes a parameter
  (`x_0` or `x_1`). Its tree `a` is an `OpTree`: parameters and integer binary operators at `t`;
* **value:** an `OpTree`.

`OpTree.toX t` embeds an `OpTree` as an `XTree` at type `t`. `pwStmts ws e` is the same body as
generated statements (`GStmt`) of the parse lane: one `setTree` per write, then `tree e`.

This is a named subprofile. It is not every `XTrees` module: there are no declared locals,
literals, `tee`, calls, conversions or other nodes. The theorem about it (`XTreeSource.Thms`)
covers decompile, render and parse only. It does not claim Wasm reconstruction (lowering) or
semantic equivalence. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- An operator tree as an `XTree` at integer type `t`. -/
def OpTree.toX (t : Silmaril.Wasm.IntType) : OpTree → XTree
  | .param k => .local k.val
  | .bin o a b => .bin t o (a.toX t) (b.toX t)

/-- The function: signature `(t, t) → t`, no declared locals, writes `ws` to parameters, value
`e`. -/
def pwFn (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) : XFnL :=
  ⟨([.int t, .int t], .int t), [], ws.map (fun w => (w.1.val, w.2.toX t)), e.toX t⟩

/-- The module: the single function `pwFn t ws e`, exported as `"run"`. -/
def pwMod (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Silmaril.Wasm.Module :=
  xtreesModL [("run", pwFn t ws e)]

/-- The body as the parse lane's generated statements: one `setTree` per write, then the value. -/
def pwStmts (ws : List (Fin 2 × OpTree)) (e : OpTree) : List GStmt :=
  ws.map (fun w => .setTree w.1.val w.2) ++ [.tree e]

end Silmaril.Wasm.Wax.Full.Decompile.Param

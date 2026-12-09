module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs

@[expose] public section

/-! # Declared locals read as operands: a named subprofile of `XTrees`

An `LFn` is one exported function `run : (t, t) → t` at an integer type `t`, with:
* `nl` declared locals of type `t`, written `let x_k: T;` for `k = 2, …, nl + 1`;
* writes `(k, a)`: `local.set k` of an `LTree (2 + nl)`, to any local `k < 2 + nl`;
* a result value `e : LTree (2 + nl)`.

Unlike `DFn`, whose trees read only the parameters, every tree here may read any local `x_k`
(`LTree`). A declared local read before any write holds Wasm's default value. This profile's
claims are structural (decompile, render, parse) and do not depend on it.

`lStmts f` is the body as statements (`LStmt`): the declarations, the writes, then the value.

**Scope.** These are decompile, render and parse claims only. A successful parse-back says
nothing about WAX elaboration, lowering, compilation or semantic equivalence. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A function whose writes and result are trees over its parameters and declared locals. -/
structure LFn where
  t : Silmaril.Wasm.IntType
  nl : Nat
  ws : List (Fin (2 + nl) × LTree (2 + nl))
  e : LTree (2 + nl)
  bounded : 2 + nl < 2 ^ 32

/-- The function as an `XTrees` function. -/
def LFn.toX (f : LFn) : XFnL :=
  ⟨([.int f.t, .int f.t], .int f.t), List.replicate f.nl (.int f.t),
    f.ws.map (fun w => (w.1.val, w.2.toX f.t)), f.e.toX f.t⟩

/-- The module: the single function `f.toX`, exported as `"run"`. -/
def lMod (f : LFn) : Silmaril.Wasm.Module := xtreesModL [("run", f.toX)]

/-- One statement of the body. -/
inductive LStmt (n : Nat) where
  | decl (k : Nat)
  | set (k : Nat) (a : LTree n)
  | value (e : LTree n)

/-- The body as statements: the declarations, the writes, then the value. -/
def lStmts (f : LFn) : List (LStmt (2 + f.nl)) :=
  (List.range f.nl).map (fun j => .decl (2 + j)) ++ f.ws.map (fun w => .set w.1.val w.2) ++
    [.value f.e]

/-- A statement's Wax AST. -/
def LStmt.wax {n : Nat} (t : Silmaril.Wasm.IntType) : LStmt n → Instr Loc
  | .decl k => Convert.mk (.let_ [(some (Convert.ident (Convert.localName k)),
      some (Convert.numType (.int t)))] none)
  | .set k a => Convert.mk (.set (Convert.ident (Convert.localName k)) none a.wax)
  | .value e => e.wax

end Silmaril.Wasm.Wax.Full.Decompile.Param

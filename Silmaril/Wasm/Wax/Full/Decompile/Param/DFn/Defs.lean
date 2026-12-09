module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs

@[expose] public section

/-! # Declared locals: a named subprofile of `XTrees` for the source prefix

A `DFn` is one exported function `run : (t, t) → t` at an integer type `t`, with:
* `nl` **declared locals**, all of type `t`. Mixed widths are not covered. Production writes them
  as `let x_k: T;` for `k = 2, …, nl + 1`;
* **writes** `(k, a)`: `local.set k` of an `OpTree` `a`, to any local `k < 2 + nl` (a parameter or
  a declared local). The trees read only the parameters `x_0` and `x_1`. `OpTree` is not
  generalized to local leaves here;
* a **result read** `x_r` of any local `r < 2 + nl`, as the body's final value.

**Read-before-write.** A declared local's initial value is Wasm's default, zero. The profile
excludes a result read that would rely on it (`readAfterWrite`): `r` is a parameter, or some
write targets `r`. The decompile, render and parse claims are structural and do not use this
field. It only keeps the profile from depending on Wasm's zero default.

`dStmts f` is the body as statements (`DStmt`): the declarations, the writes, then the read.

**Scope.** These are decompile, render and parse claims only. A successful parse-back says
nothing about WAX elaboration, lowering, compilation or semantic equivalence. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- One statement of a declared-local body. -/
inductive DStmt where
  | decl (k : Nat)
  | set (k : Nat) (a : OpTree)
  | read (k : Nat)

/-- A declared-local function. -/
structure DFn where
  t : Silmaril.Wasm.IntType
  nl : Nat
  ws : List (Fin (2 + nl) × OpTree)
  r : Fin (2 + nl)
  bounded : 2 + nl < 2 ^ 32
  readAfterWrite : r.val < 2 ∨ r ∈ ws.map (·.1)

/-- The function as an `XTrees` function. -/
def DFn.toX (f : DFn) : XFnL :=
  ⟨([.int f.t, .int f.t], .int f.t), List.replicate f.nl (.int f.t),
    f.ws.map (fun w => (w.1.val, w.2.toX f.t)), .local f.r.val⟩

/-- The module: the single function `f.toX`, exported as `"run"`. -/
def dMod (f : DFn) : Silmaril.Wasm.Module := xtreesModL [("run", f.toX)]

/-- The body as statements: one declaration per declared local, the writes, then the read. -/
def dStmts (f : DFn) : List DStmt :=
  (List.range f.nl).map (fun j => .decl (2 + j)) ++ f.ws.map (fun w => .set w.1.val w.2) ++
    [.read f.r.val]

/-- A statement's Wax AST. -/
def DStmt.wax (t : Silmaril.Wasm.IntType) : DStmt → Instr Loc
  | .decl k => Convert.mk (.let_ [(some (Convert.ident (Convert.localName k)),
      some (Convert.numType (.int t)))] none)
  | .set k a => Convert.mk (.set (Convert.ident (Convert.localName k)) none a.wax)
  | .read k => Convert.mk (.get (Convert.ident (Convert.localName k)))

/-- A statement's token kinds, without its `;`. -/
def DStmt.kinds (t : Silmaril.Wasm.IntType) : DStmt → List Token
  | .decl k => [.let_, .ident (Convert.localName k), .colon, .ident (tyName t)]
  | .set k a => [.ident (Convert.localName k), .equal] ++ a.kinds 0
  | .read k => [.ident (Convert.localName k)]

end Silmaril.Wasm.Wax.Full.Decompile.Param

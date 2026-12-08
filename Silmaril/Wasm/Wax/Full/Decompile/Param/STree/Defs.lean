module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs

@[expose] public section

/-! # Structured `i32` expressions: the shared model

`STree` is a recursive `i32` expression over the two parameters `x_0`, `x_1`. Its nodes are:
* a leaf `x_k`;
* an integer binary operator (rotations included);
* a value block `do i32 { e }`;
* a value `if` `if c => i32 { a } else { b }`.

Blocks and `if`s nest arbitrarily, so an `if` may sit inside a block, inside a branch, or as
another `if`'s condition. This module has definitions only and is language-neutral. It imports
no WAT, binary, resolve or lowering proof, so each of those lanes can state its result over the
same model:
* `stTcode e`: the explicit lowered text code, with one unlabelled `block` and one unlabelled
  `if`, each of block type `i32`, per node;
* `stCode e`: the Core code, with `block`/`if_` of value type `i32`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Structured `i32` expressions with nested value blocks and value `if`s. -/
inductive STree where
  | local (k : Fin 2)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : STree)
  | blk (e : STree)
  | ite (c a b : STree)

/-- The explicit lowered text code. -/
def stTcode : STree → List Target.TInstr
  | .local k => [.localGet (.id (Convert.localName k.val))]
  | .bin o a b => stTcode a ++ stTcode b ++ [.binOp (tnum .i32 o)]
  | .blk e => [.block none (some (.valType (tval .i32))) (stTcode e)]
  | .ite c a b => stTcode c ++ [.if none (some (.valType (tval .i32))) (stTcode a) (stTcode b)]

/-- The Core code. -/
def stCode : STree → List Silmaril.Wasm.Instr
  | .local k => [.localGet ⟨Convert.idx k.val⟩]
  | .bin o a b => stCode a ++ stCode b ++ [.intBinOp .i32 o]
  | .blk e => [.block (.value (.num (.int .i32))) (stCode e)]
  | .ite c a b => stCode c ++ [.if_ (.value (.num (.int .i32))) (stCode a) (stCode b)]

end Silmaril.Wasm.Wax.Full.Decompile.Param

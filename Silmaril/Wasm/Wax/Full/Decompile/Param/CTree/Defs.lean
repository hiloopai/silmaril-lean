module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs

@[expose] public section

/-! # A parametric profile: integer operator trees with constant leaves

`CTree t` extends `OpTree`. A leaf is either a parameter `param k` (`k : Fin 2`) or a constant
`lit b` for any bit pattern `b : BitVec t.width`, and a node is `bin o a b` for any integer binary
operator. `CTree.code t c` is the post-order stack code: `local.get k`, `t.const b`, and the code
of `a`, then the code of `b`, then `t.o`. The module is the existing `treeMod t (c.code t)`.

The expected Wax AST is stated explicitly, without referring to the production literal printer.
A constant leaf is `litWax t b`:

* the decimal digits of `|b.toInt|`, the signed value of the bit pattern;
* under a unary minus (`signed true`) exactly when `b.toInt < 0`;
* at `i64`, wrapped in the type ascription `(… : i64)` (`ascribed .i64`). At `i32` there is no
  ascription.

`CTree.Thms` proves that this agrees with the production `Convert.intLit` (`intLit_eq_litWax`).
`ctreeAst t c` is `treeAst` with body `CTree.wax c`. `OpTree.toC` embeds `OpTree` as the
constant-free trees, with the same code and the same AST. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- An integer expression over the two parameters and constants of type `t`. -/
inductive CTree (t : Silmaril.Wasm.IntType) where
  | param (k : Fin 2)
  | lit (b : BitVec t.width)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : CTree t)

/-- The post-order stack code of a tree. -/
def CTree.code {t : Silmaril.Wasm.IntType} : CTree t → List Silmaril.Wasm.Instr
  | .param k => [.localGet ⟨⟨k.val, by omega⟩⟩]
  | .lit b => [.intConst t b]
  | .bin o a b => a.code ++ b.code ++ [.intBinOp t o]

/-- The expected Wax expression of the constant `b` of type `t`: signed decimal digits, and an
`i64` ascription at `i64`. -/
def litWax : (t : Silmaril.Wasm.IntType) → BitVec t.width → Instr Loc
  | .i32, b => signed (decide (b.toInt < 0)) (.int (toString b.toInt.natAbs))
  | .i64, b => ascribed .i64 (signed (decide (b.toInt < 0)) (.int (toString b.toInt.natAbs)))

/-- The Wax expression of a tree, as the decompiler writes it. -/
def CTree.wax {t : Silmaril.Wasm.IntType} : CTree t → Instr Loc
  | .param k => Convert.mk (.get (Convert.ident (Convert.localName k.val)))
  | .lit b => litWax t b
  | .bin o a b => binBody o a.wax b.wax

/-- The expected AST of `treeMod t (c.code)`. -/
def ctreeAst (t : Silmaril.Wasm.IntType) (c : CTree t) : Module Loc :=
  let vt := Convert.numType (.int t)
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[Convert.L (none, vt), Convert.L (none, vt)], [vt]⟩, none, true, none, none⟩ :
        SubType))]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), vt),
      Convert.L (some (Convert.ident (Convert.localName 1)), vt)], [vt]⟩)
    (none, [c.wax]) [Convert.stringAttr "export" "run"])]

/-- `OpTree` as the constant-free `CTree`s. -/
def OpTree.toC {t : Silmaril.Wasm.IntType} : OpTree → CTree t
  | .param k => .param k
  | .bin o a b => .bin o a.toC b.toC

end Silmaril.Wasm.Wax.Full.Decompile.Param

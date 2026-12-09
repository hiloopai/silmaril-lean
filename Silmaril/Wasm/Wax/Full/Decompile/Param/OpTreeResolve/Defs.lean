module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs

@[expose] public section

/-! # The lowered operator-tree module

`treeLowered t e` models the text-level target module that production lowering is expected to
produce for `treeAst t e`. It is a model only. No lowering theorem is claimed;
`OpTreeResolve.Tests` checks agreement with production lowering on samples. Its fields are:

* `(type $t_0 (func (param T) (param T) (result T)))`;
* `(func $f_0 (type $t_0) (param $x_0 T) (param $x_1 T) (result T) <body> (export "run"))`,
  with no locals and no priority.

The body is `OpTree.tcode t e`, the post-order code of the tree in text form: `local.get $x_k` for
a leaf, and `t.o` for a node. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The target signedness of a source signedness. -/
def tsign : Silmaril.Wasm.Signedness → Target.Signage
  | .signed => .signed
  | .unsigned => .unsigned

/-- The target integer operator of a source integer operator. -/
def tbop : Silmaril.Wasm.IntBinOp → Target.IntBinOp
  | .add => .add | .sub => .sub | .mul => .mul
  | .div s => .div (tsign s) | .rem s => .rem (tsign s)
  | .and => .and | .or => .or | .xor => .xor | .shl => .shl
  | .shr s => .shr (tsign s)
  | .rotl => .rotl | .rotr => .rotr

/-- The target operator at integer type `t`. -/
def tnum (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    Target.NumOp Target.IntBinOp Target.FloatBinOp :=
  match t with
  | .i32 => .i32 (tbop o)
  | .i64 => .i64 (tbop o)

/-- The target value type of an integer type. -/
def tval : Silmaril.Wasm.IntType → Target.TValType
  | .i32 => .i32
  | .i64 => .i64

/-- The post-order text code of a tree at integer type `t`. -/
def OpTree.tcode (t : Silmaril.Wasm.IntType) : OpTree → List Target.TInstr
  | .param k => [.localGet (.id (Convert.localName k.val))]
  | .bin o a b => a.tcode t ++ b.tcode t ++ [.binOp (tnum t o)]

/-- The lowered operator-tree module. -/
def treeLowered (t : Silmaril.Wasm.IntType) (e : OpTree) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[(some (Convert.localName 0), tval t),
            (some (Convert.localName 1), tval t)], results := #[tval t] })
          []
          (e.tcode t)
          ["run"]
          none ] }

end Silmaril.Wasm.Wax.Full.Decompile.Param

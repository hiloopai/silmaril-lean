module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs

@[expose] public section

/-! # The lowered constant-tree module

`ctreeLowered t c` models the text-level target module that production lowering is expected to
produce for `ctreeAst t c`. It is a model only. No lowering theorem is claimed;
`CTreeResolve.Tests` checks agreement with production lowering on samples.

It is `treeLowered` with body `CTree.tcode c`, the post-order text code of the tree:

* a parameter `param k` is `local.get $x_k`;
* a constant `lit b` is `t.const "s"`, where `s = Literal.intSpelling b` is the signed decimal
  spelling of `b` (for example `"-5"` or `"-2147483648"`). The model folds the AST's unary minus
  into this spelling and carries the `i64` ascription as the width of the `i64.const` instruction.
  That this is what production lowering does is modeled behavior, confirmed only by the sample
  tests, not by a lowering theorem;
* a node `bin o a b` is the code of `a`, then the code of `b`, then `t.o`.

The type `t_0`, the parameters `x_0` and `x_1`, the export `run`, the empty locals and the
absent priority are as in `treeLowered`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The text constant of the bit pattern `b` at integer type `t`: its signed decimal spelling,
with the width carried by the constructor. -/
def tconst : (t : Silmaril.Wasm.IntType) → BitVec t.width → Target.TConst
  | .i32, b => .i32 (Literal.intSpelling b)
  | .i64, b => .i64 (Literal.intSpelling b)

/-- The post-order text code of a constant tree. -/
def CTree.tcode {t : Silmaril.Wasm.IntType} : CTree t → List Target.TInstr
  | .param k => [.localGet (.id (Convert.localName k.val))]
  | .lit b => [.const (tconst t b)]
  | .bin o a b => a.tcode ++ b.tcode ++ [.binOp (tnum t o)]

/-- The lowered constant-tree module. -/
def ctreeLowered (t : Silmaril.Wasm.IntType) (c : CTree t) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[(some (Convert.localName 0), tval t),
            (some (Convert.localName 1), tval t)], results := #[tval t] })
          []
          c.tcode
          ["run"]
          none ] }

end Silmaril.Wasm.Wax.Full.Decompile.Param

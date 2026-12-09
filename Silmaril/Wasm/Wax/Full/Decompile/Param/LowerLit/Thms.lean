module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncWith.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerLit

/-! # `lowerWith` on a typed `i32` literal and on its negation

The production dispatcher `Lower.lowerWith` on one typed literal node, for any lanes, typing
and lowering state. The premises are about the typed input only: the node's shape, empty
hints on the outer node, and the value type the typing assigns to the `.int` node.

* `lowerWith_int`: `.int s` typed `i32` lowers to `[i32.const s]`.
* `lowerWith_negInt`: `-(.int n)`, the `.int n` typed `i32` and `Lower.negFits 32 n`, lowers to
  the one constant `[i32.const ("-" ++ n)]`: the fold branch of `Lower.lowerDescWith`, not the
  `0 - e` sequence of `Lower.negCode`. The operand is not lowered, so its hints do not matter.
* `lowerWith_typedIntLit`: for **every** `b : BitVec 32`, the typed decompiler literal
  `typedIntLit b …` lowers to `[i32.const (intSpelling b)]`. The negative branch discharges
  `negFits 32` by signed arithmetic (`Literal.negFits_neg`: the magnitude `-b.toInt ≤ 2³¹`), so
  the minimum `-2147483648` is covered by the same proof as every other negative value.

All three leave the lowering state unchanged; in particular no local is allocated.

* `lowerFuncWith_typedIntLit`: with the body `[typedIntLit b …]`, the constant template's
  function lowers to `constFuncField (intSpelling b)`. This discharges the body premises `hB`,
  `hcode` and `hst` of `lowerFuncWith_constFuncField`, leaving only the typed-input premises.

Not stated here: that elaboration of `Convert.intLit .i32 b` produces `typedIntLit b …` with
the `.int` node typed `i32` (`hT`). That is the elaboration lane's projection.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerWith_int (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (s : String) (a : Annot) (h : Hints) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (.mk (.int s) a h) = some .i32) :
    ((Lower.lowerWith lanes (.mk (.int s) a h)).run t).run st = .ok ([.const (.i32 s)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerWith_int lanes t st s a h hh hT

theorem lowerWith_negInt (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (n : String) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (.mk (.int n) ai hi) = some .i32) (hfit : Lower.negFits 32 n = true) :
    ((Lower.lowerWith lanes (.mk (.unOp op (.mk (.int n) ai hi)) a h)).run t).run st =
      .ok ([.const (.i32 ("-" ++ n))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerWith_negInt lanes t st n op a ai h hi hop hh hT hfit

theorem lowerWith_typedIntLit (lanes : List Lower.LowerLane) (t : Typing)
    (st : Lower.LState) (b : BitVec 32) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (typedIntLeaf b a ai h hi) = some .i32) :
    ((Lower.lowerWith lanes (typedIntLit b op a ai h hi)).run t).run st =
      .ok ([.const (.i32 (Decompile.Literal.intSpelling b))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerWith_typedIntLit lanes t st b op a ai h hi hop hh hT

theorem lowerFuncWith_typedIntLit (b : BitVec 32) (store : Elab.Store) (op : Located UnOp)
    (a ai : Annot) (h hi : Hints) (hop : op.desc = .neg)
    (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType?
        ⟨store, { remap := (constFieldCtx b).info.remap,
                  structFields := (constFieldCtx b).info.structFields }⟩
        (typedIntLeaf b a ai h hi) = some .i32) :
    Lower.lowerFuncWith (constFieldCtx b).lanes
      ⟨store, { remap := (constFieldCtx b).info.remap,
                structFields := (constFieldCtx b).info.structFields }⟩
      (Located.noLoc "f_0") (some (Located.noLoc "t_0")) (some ⟨[], [.i32]⟩)
      [typedIntLit b op a ai h hi] [exportRun] none =
    .ok (constFuncField (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerFuncWith_typedIntLit b store op a ai h hi hop hh hT

end Silmaril.Wasm.Wax.Full.Decompile.Param

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerLitI64

/-! # `lowerWith` on the typed `i64` literal, every `BitVec 64`

These are equations of the production dispatcher on one typed node. They hold for any lanes,
typing and lowering state. The premises concern only the typed input: its shape, empty hints on
the outer nodes, and the value type the typing assigns to the `.int` node.

* `lowerAt_int_i64`: at every positive fuel `n + 1`, `.int s` lowers to `[i64.const s]`.
  Premises: the node's hints are empty, and its `valType?` is `some .i64`.
* `lowerAt_negInt_i64`: at every positive fuel `n + 1`, `-(.int s)` lowers to the one folded
  constant `[i64.const ("-" ++ s)]`. Premises:
  * the operator is `.neg`;
  * the outer node's hints are empty;
  * the `.int s` node's `valType?` is `some .i64`;
  * `Lower.negFits 64 s`.

  The operand's own hints are not read.
* `lowerAt_ascribed`: at every positive fuel `n + 1`, `(v : T)` lowers to the code `v` lowers
  to at fuel `n`. Premise: the cast node's hints are empty. The ascription emits nothing.
* `lowerWith_typedI64Lit`: for every `b : BitVec 64`, the typed decompiler literal
  `typedI64Lit b …` lowers to `[i64.const (intSpelling b)]`, at the production fuel
  `Lower.dispatchFuel`. The proof uses only `2 ≤ Lower.dispatchFuel`. Premises:
  * `op.desc = .neg`;
  * empty hints `h` on the inner node and `hc` on the cast node;
  * the `.int` leaf `typedI64Leaf b …` has `valType? = some .i64`. The negative branch discharges
  `negFits 64` by signed arithmetic (`Literal.negFits_neg`, magnitude `≤ 2⁶³`). So the minimum
  is covered by the same proof.
* **The signed minimum, explicitly:**
  * `intSpelling_i64_min`: the spelling of `-2⁶³` is `"-" ++ toString 2⁶³`.
  * `negFits_i64_min`: the fold guard holds on its magnitude.

All of these leave the lowering state unchanged; in particular no local is allocated. That
elaboration of `Convert.intLit .i64 b` produces `typedI64Lit b …` with the leaf typed `i64` is
the elaboration lane's, and is not stated here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerAt_int_i64 (lanes : List Lower.LowerLane) (n : Nat) (t : Typing) (st : Lower.LState)
    (s : String) (a : Annot) (h : Hints) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (.mk (.int s) a h) = some .i64) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.int s) a h)).run t).run st =
      .ok ([.const (.i64 s)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerAt_int_i64 lanes n t st s a h hh hT

theorem lowerAt_negInt_i64 (lanes : List Lower.LowerLane) (n : Nat) (t : Typing)
    (st : Lower.LState) (s : String) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (.mk (.int s) ai hi) = some .i64) (hfit : Lower.negFits 64 s = true) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.unOp op (.mk (.int s) ai hi)) a h)).run t).run st =
      .ok ([.const (.i64 ("-" ++ s))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerAt_negInt_i64 lanes n t st s op a ai h hi hop hh hT hfit

theorem lowerAt_ascribed (lanes : List Lower.LowerLane) (n : Nat) (t : Typing) (st : Lower.LState)
    (v : TypedInstr) (T : ValType) (a : Annot) (h : Hints) (hh : Lower.Hints.isEmpty h = true)
    (code : List Target.TInstr) (st' : Lower.LState)
    (hv : ((Lower.lowerAt lanes n v).run t).run st = .ok (code, st')) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.cast v (.ascribed T)) a h)).run t).run st =
      .ok (code, st') :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerAt_ascribed lanes n t st v T a h hh code st' hv

theorem lowerWith_typedI64Lit (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (b : BitVec 64) (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hhc : Lower.Hints.isEmpty hc = true)
    (hT : t.valType? (typedI64Leaf b a ai h hi) = some .i64) :
    ((Lower.lowerWith lanes (typedI64Lit b op a ai ac h hi hc)).run t).run st =
      .ok ([.const (.i64 (Decompile.Literal.intSpelling b))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerWith_typedI64Lit lanes t st b op a ai ac h hi hc
    hop hh hhc hT

theorem intSpelling_i64_min :
    Decompile.Literal.intSpelling (BitVec.ofInt 64 (-2 ^ 63)) = "-" ++ toString (2 ^ 63 : Nat) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.intSpelling_i64_min

theorem negFits_i64_min : Lower.negFits 64 (toString (2 ^ 63 : Nat)) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.negFits_i64_min

end Silmaril.Wasm.Wax.Full.Decompile.Param

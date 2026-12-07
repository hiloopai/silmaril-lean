module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerNodes

/-! # Generic production lowering equations, one per typed constructor

These are equations of production `Lower.lowerAt` on one typed node. They are stated for
arbitrary subterms, so they do not depend on the exact typed shape that elaboration produces.
For each constructor, the node's code is computed from its children's lowering results, and the
lowering state is threaded through. Typing facts appear only where the dispatcher reads them.
All of these lemmas require **empty hints on the node itself**.

* `lowerAt_getLocal`: a bound local `x` is `local.get w`, and the state is unchanged.
* `lowerAt_int`: an integer literal typed `ty` is the one constant `Lower.const ty s`, and the
  state is unchanged. This holds for any lanes.
* `lowerAt_binOp`: an infix operator, with the left operand of a non-reference type `ty`, is
  `ca ++ cb ++ [ins]`, where `binop op ty = .ok ins`. This holds for any lanes, because the
  dispatcher handles non-reference operators itself.
* `lowerAt_method`: a numeric method call `a.m(args)` over the registered lanes `lanesWith L`,
  with the receiver of a non-reference type `ty`. The control lane declines it
  (`control_method`), and the numeric-methods lane emits `ca ++ cs.flatten ++ [ins]`, where
  `methodInstr m ty = some ins`. Rotations are the case `m = rotl`/`rotr`.
* A direct call is `KTreesLowerCall.lowerAt_directCall`. Ascriptions and folded negative
  literals are `LowerLitI64.lowerAt_ascribed` and `lowerAt_negInt_i64` (and the `i32` analogue in
  `KTreesLowerBody`).

Each step uses one unit of `lowerAt` fuel and lowers the children with what is left.
No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

theorem lowerAt_getLocal (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (x : Ident) (a : Annot) (h : Hints) (hh : Lower.Hints.isEmpty h = true) (w : String)
    (hl : st.locals.lookup x.desc = some w) :
    ((lowerAt lanes (n + 1) (.mk (.get x) a h)).run T).run st = .ok ([.localGet (.id w)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerNodes.lowerAt_getLocal lanes n T st x a h hh w
    hl

theorem lowerAt_int (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState) (s : String)
    (a : Annot) (h : Hints) (hh : Lower.Hints.isEmpty h = true) (ty : ValType)
    (hT : T.valType? (.mk (.int s) a h) = some ty) (ins : Target.TInstr)
    (hc : Lower.const ty s = .ok ins) :
    ((lowerAt lanes (n + 1) (.mk (.int s) a h)).run T).run st = .ok ([ins], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerNodes.lowerAt_int lanes n T st s a h hh ty hT
    ins hc

theorem lowerAt_binOp (lanes : List LowerLane) (n : Nat) (T : Typing) (st0 st1 st2 : LState)
    (op : Located BinOp) (ta tb : TypedInstr) (an : Annot) (h : Hints)
    (hh : Lower.Hints.isEmpty h = true) (ty : ValType) (hT : T.valType? ta = some ty)
    (hnr : ∀ r, ty ≠ .ref r) (ins : Target.TInstr) (hb : binop op.desc ty = .ok ins)
    (ca cb : List Target.TInstr)
    (ea : ((lowerAt lanes n ta).run T).run st0 = .ok (ca, st1))
    (eb : ((lowerAt lanes n tb).run T).run st1 = .ok (cb, st2)) :
    ((lowerAt lanes (n + 1) (.mk (.binOp op ta tb) an h)).run T).run st0 =
      .ok (ca ++ cb ++ [ins], st2) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerNodes.lowerAt_binOp lanes n T st0 st1 st2 op ta
    tb an h hh ty hT hnr ins hb ca cb ea eb

theorem control_method (hk : LowerHooks) (ta : TypedInstr) (m : Ident) (am an : Annot)
    (hm h : Hints) (args : List TypedInstr) :
    Control.lane.run hk (.mk (.call (.mk (.structGet ta m) am hm) args) an h) = pure none :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerNodes.control_method hk ta m am an hm h args

theorem lowerAt_method (L : GC.LEnv) (n : Nat) (ta : TypedInstr) (m : Ident) (am an : Annot)
    (hm h : Hints) (hh : Lower.Hints.isEmpty h = true) (args : List TypedInstr) (T : Typing)
    (st0 st1 st2 : LState) (hn : Methods.numericMethods.contains m.desc = true) (ty : ValType)
    (hT : T.valType? ta = some ty) (hnr : ∀ r, ty ≠ .ref r) (ins : Target.TInstr)
    (hi : Methods.methodInstr m.desc ty = some ins) (ca : List Target.TInstr)
    (cs : List (List Target.TInstr))
    (ea : ((lowerAt (lanesWith L) n ta).run T).run st0 = .ok (ca, st1))
    (es : ((args.mapM (lowerAt (lanesWith L) n)).run T).run st1 = .ok (cs, st2)) :
    ((lowerAt (lanesWith L) (n + 1) (.mk (.call (.mk (.structGet ta m) am hm) args) an h)).run
        T).run st0 =
      .ok (ca ++ cs.flatten ++ [ins], st2) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerNodes.lowerAt_method L n ta m am an hm h hh args
    T st0 st1 st2 hn ty hT hnr ins hi ca cs ea es

end Silmaril.Wasm.Wax.Full.Decompile.Param

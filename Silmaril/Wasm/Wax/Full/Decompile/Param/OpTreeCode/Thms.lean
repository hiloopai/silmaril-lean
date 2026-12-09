module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode

@[expose] public section

/-! # Production lowering of typed operator trees: code equations

Conditional on typing facts about the elaborator's output (`OpTree.TypedInt`), empty source hints
(`OpTree.NoHints`) and enough fuel, production lowering of `e.typedAt i c` succeeds with the
post-order text code `e.tcode t` and leaves the lowering state unchanged. The typing facts and
the typed body itself are the elaborator's obligations; this file does not discharge them. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

/-- The production `binop` table at an integer type agrees with `tnum` on rotation-free
operators. -/
theorem binop_intBinOp (o : Silmaril.Wasm.IntBinOp) (op : BinOp)
    (hop : Convert.intBinOp o = some op) (t : Silmaril.Wasm.IntType) :
    Lower.binop op (ival t) = .ok (.binOp (tnum t o)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode.binop_intBinOp o op hop t

/-- Production `lowerAt` on a typed operator tree. -/
theorem lowerAt_typedAt_code (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (t : Silmaril.Wasm.IntType)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (n : Nat) (e : OpTree) (i : Instr Loc) (c : Nat) (hd : e.depth < n) (hs : e.Shaped i)
    (hty : e.TypedInt T t i c) (hh : e.NoHints i) :
    ((Lower.lowerAt lanes n (e.typedAt i c)).run T).run st = .ok (e.tcode t, st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode.lowerAt_typedAt_code lanes T st t hloc
    n e i c hd hs hty hh

/-- Production `lowerWith` on a typed operator tree from the function-entry state of
`treeSign t`. -/
theorem lowerWith_typedAt_entry_code (lanes : List Lower.LowerLane) (T : Typing)
    (t : Silmaril.Wasm.IntType) (e : OpTree) (i : Instr Loc) (c : Nat)
    (hd : e.depth < Lower.dispatchFuel) (hs : e.Shaped i) (hty : e.TypedInt T t i c)
    (hh : e.NoHints i) :
    ((Lower.lowerWith lanes (e.typedAt i c)).run T).run
      (Fragment.lowerEntry none (treeSign t).params) =
      .ok (e.tcode t, Fragment.lowerEntry none (treeSign t).params) :=
  lowerAt_typedAt_code lanes T _ t (lowerEntry_treeSign_lookup t) _ e i c hd hs hty hh

/-- The singleton typed-body map that the driver's `hcode` premise runs, for a typed operator
tree body. `T`, `c` and the typed body are inputs: whether elaboration produces them is not
claimed here. -/
theorem mapM_typedAt_entry_code (lanes : List Lower.LowerLane) (T : Typing)
    (t : Silmaril.Wasm.IntType) (e : OpTree) (i : Instr Loc) (c : Nat)
    (hd : e.depth < Lower.dispatchFuel) (hs : e.Shaped i) (hty : e.TypedInt T t i c)
    (hh : e.NoHints i) :
    (([e.typedAt i c].mapM (Lower.lowerWith lanes)).run T).run
      (Fragment.lowerEntry none (treeSign t).params) =
      .ok ([e.tcode t], Fragment.lowerEntry none (treeSign t).params) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode.mapM_singleton _ _ _ _ _
    (lowerWith_typedAt_entry_code lanes T t e i c hd hs hty hh)

end Silmaril.Wasm.Wax.Full.Decompile.Param

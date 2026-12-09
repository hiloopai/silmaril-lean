module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeLocals.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeLocals

@[expose] public section

/-! # Lowering state invariance for typed operator trees: theorems

`lowerAt_typedAt_state`: if both parameter names are locals of `st` and no `binOp` left operand
has a reference type (`OpTree.NoRefLeft`), then a successful production `lowerAt` run on the
typed tree `e.typedAt i c` of a shaped `i` returns the lowering state `st` unchanged, at any
fuel and for arbitrary hints. In particular `st.locals` is unchanged after each earlier
sibling, so the entry lookup still holds at every leaf.

This does not hold for every instruction lowered by `Lower.lowerWith`: `let` allocates and binds
locals, and the lanes run on a reference-typed `binOp` or an unbound `get` may change the state.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

/-- A successful lowering of a typed operator tree leaves the lowering state unchanged. -/
theorem lowerAt_typedAt_state (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2, ∃ w, st.locals.lookup (Convert.localName k.val) = some w)
    (n : Nat) (e : OpTree) (i : Instr Loc) (c : Nat) (hs : e.Shaped i) (hn : e.NoRefLeft T i c)
    (r : List Target.TInstr) (st' : LState)
    (h : ((Lower.lowerAt lanes n (e.typedAt i c)).run T).run st = .ok (r, st')) : st' = st :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeLocals.lowerAt_typedAt_state lanes T st hloc
    n e i c hs hn r st' h

/-- The locals after a successful lowering of a typed operator tree are the locals before it. -/
theorem lowerAt_typedAt_locals (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2, ∃ w, st.locals.lookup (Convert.localName k.val) = some w)
    (n : Nat) (e : OpTree) (i : Instr Loc) (c : Nat) (hs : e.Shaped i) (hn : e.NoRefLeft T i c)
    (r : List Target.TInstr) (st' : LState)
    (h : ((Lower.lowerAt lanes n (e.typedAt i c)).run T).run st = .ok (r, st')) :
    st'.locals = st.locals := by
  rw [lowerAt_typedAt_state lanes T st hloc n e i c hs hn r st' h]

/-- `lowerAt_typedAt_state` at production fuel (`Lower.lowerWith`). -/
theorem lowerWith_typedAt_state (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2, ∃ w, st.locals.lookup (Convert.localName k.val) = some w)
    (e : OpTree) (i : Instr Loc) (c : Nat) (hs : e.Shaped i) (hn : e.NoRefLeft T i c)
    (r : List Target.TInstr) (st' : LState)
    (h : ((Lower.lowerWith lanes (e.typedAt i c)).run T).run st = .ok (r, st')) : st' = st :=
  lowerAt_typedAt_state lanes T st hloc _ e i c hs hn r st' h

/-- At the driver's function-entry state for `treeSign t`, a successful lowering of a typed
operator tree returns that entry state. -/
theorem lowerWith_typedAt_entry (lanes : List Lower.LowerLane) (T : Typing)
    (t : Silmaril.Wasm.IntType) (e : OpTree) (i : Instr Loc) (c : Nat) (hs : e.Shaped i)
    (hn : e.NoRefLeft T i c) (r : List Target.TInstr) (st' : LState)
    (h : ((Lower.lowerWith lanes (e.typedAt i c)).run T).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (r, st')) :
    st' = Fragment.lowerEntry none (treeSign t).params :=
  lowerWith_typedAt_state lanes T _ (fun k => ⟨_, lowerEntry_treeSign_lookup t k⟩) e i c hs hn
    r st' h

end Silmaril.Wasm.Wax.Full.Decompile.Param

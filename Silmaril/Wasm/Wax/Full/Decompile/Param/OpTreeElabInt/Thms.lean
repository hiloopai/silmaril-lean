module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt

@[expose] public section

/-! # Production elaboration of rotation-free operator trees

This extends `OpTreeElab` (parameters with `+ - *`) to every operator except `rotl` and `rotr`,
on the production dispatcher `Elab.elabAt`:

* `elabAt_binOp_int`: for `and`, `or`, `xor`, `shl`, `shr`, `div` and `rem` (`IntCheckOp`),
  operand cells both typed `i32` (or both `i64`) give `binOp op a' b'` typed with the left
  cell. The store becomes `merge ca cb (valtype t)`, because `checkInt` unifies the operands.
* `merge_inv`: a merge that links a higher root to a lower root preserves `StoreInv` and leaves
  the nodes below the region unchanged. `find_bounds`: under `StoreInv`, region cells hold
  `valtype t`, and their roots lie in the region at or below them.
* `elabAt_noRot`: for every rotation-free tree, every fuel `n ≥ e.depth`, and every state
  with both parameters typed `t` and a downward-linked store, the result is exactly
  `e.typed s.store.nodes.size`, the same typed tree as `OpTree.typed`. The store `st'` has
  grown by `e.leaves`, satisfies `StoreInv st' s.store.nodes.size t`, and keeps every node below
  the original size. This is the store-extension invariant once merges are involved: the
  store is no longer `pushN`, but each tree cell is still typed `t`.

**Not covered:** `rotl`/`rotr`, which are method calls through the call lanes; the
`elabFuncWith` entry (parameter setup, `seqWith`, check position with `cfg.checked`, and the
end-of-body checks); `Elab.run`; lowering; and `Task.lowerTree`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

theorem find_bounds (st : Store) (base : Nat) (t : IValType) (hi : StoreInv st base t) (c : Nat)
    (hb : base ≤ c) (hc : c < st.nodes.size) :
    base ≤ st.find c ∧ st.find c ≤ c ∧ st.get c = .valtype t :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.find_bounds
    st base t hi c hb hc

theorem merge_inv (st : Store) (base : Nat) (t : IValType) (hi : StoreInv st base t) (a b : Cell)
    (hba : base ≤ a) (hbb : base ≤ b) (ha : a < st.nodes.size) (hb : b < st.nodes.size)
    (hlt : st.find a < st.find b) :
    StoreInv (st.merge a b (.valtype t)) base t ∧
      (st.merge a b (.valtype t)).nodes.size = st.nodes.size ∧
      (∀ i, i < base → (st.merge a b (.valtype t)).nodes[i]? = st.nodes[i]?) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.merge_inv
    st base t hi a b hba hbb ha hb hlt

theorem elabAt_binOp_int (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State) (a' b' : TypedInstr)
    (ca cb : Cell) (t : IValType) (hop : IntCheckOp op.desc)
    (ht : t.typ = .i32 ∨ t.typ = .i64)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1)) (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2)) (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype t) (htb : s2.store.get cb = .valtype t) :
    ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
      .ok (.mk (.binOp op a' b') (annot #[ca] info) hints,
        { s2 with store := s2.store.merge ca cb (.valtype t) }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.elabAt_binOp_int
    cfg n op a b info hints env s s1 s2 a' b' ca cb t hop ht ha hca hb hcb hta htb

theorem elabAt_noRot (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) (e : OpTree) (he : OpTree.NoRot e) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTyped s t → StoreDesc s.store →
      ∃ st', ((elabAt cfg (n + 1) e.wax).run env).run s =
          .ok (e.typed s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size t ∧
        ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.elabAt_noRot
    cfg env t ht e he

/-! ## Shared store facts

The helper facts behind `elabAt_noRot`, exported so that other operator-tree elaboration
topics can reuse them through this header instead of copying them:
* `get_prefix`: under `StoreDesc`, `get` depends only on the nodes at or below the cell;
* `lt_size_of_get` and `lt_of_getElem?_some`: typed cells and present indices are in range;
* `inv_make`: a fresh root starts a `StoreInv` region;
* `LocalsTyped.transfer`: parameter typing survives when the lower nodes are kept;
* `inv_widen`: invariants on adjacent regions combine;
* `OpTree.cell_range` and `OpTree.typed_cells_noRot`: the cell numbering of `OpTree.typed`. -/

theorem lt_of_getElem?_some {α} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.lt_of_getElem?_some h

theorem get_prefix (st st' : Store) (hd : StoreDesc st) (c : Nat) (hc : c < st.nodes.size)
    (hc' : c < st'.nodes.size) (hagree : ∀ i, i ≤ c → st.nodes[i]? = st'.nodes[i]?) :
    st.get c = st'.get c :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.get_prefix
    st st' hd c hc hc' hagree

theorem lt_size_of_get (st : Store) (c : Cell) (t : IValType) (h : st.get c = .valtype t) :
    c < st.nodes.size :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.lt_size_of_get
    st c t h

theorem inv_make (st : Store) (t : IValType) (hd : StoreDesc st) :
    StoreInv (st.make (.valtype t)).2 st.nodes.size t :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.inv_make
    st t hd

theorem LocalsTyped.transfer {s : State} {t : IValType} (h : LocalsTyped s t)
    (hd : StoreDesc s.store)
    (st' : Store) (hsize : s.store.nodes.size ≤ st'.nodes.size)
    (hagree : ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]?) :
    LocalsTyped { s with store := st' } t :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.LocalsTyped.transfer
    s t h hd st' hsize hagree

theorem inv_widen (st1 st2 : Store) (base base' : Nat) (t : IValType) (hbb : base ≤ base')
    (h1 : StoreInv st1 base t) (h2 : StoreInv st2 base' t)
    (hagree : ∀ i, i < base' → st2.nodes[i]? = st1.nodes[i]?) : StoreInv st2 base t :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.inv_widen
    st1 st2 base base' t hbb h1 h2 hagree

theorem OpTree.cell_range (e : OpTree) (c : Nat) : c ≤ e.cell c ∧ e.cell c < c + e.leaves :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.cell_range
    e c

theorem OpTree.typed_cells_noRot (e : OpTree) (he : OpTree.NoRot e) (c : Nat) :
    (e.typed c).info.cells = #[e.cell c] :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt.typed_cells_noRot
    e he c

end Silmaril.Wasm.Wax.Full.Decompile.Param

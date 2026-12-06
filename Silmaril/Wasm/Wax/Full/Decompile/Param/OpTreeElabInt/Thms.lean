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

end Silmaril.Wasm.Wax.Full.Decompile.Param

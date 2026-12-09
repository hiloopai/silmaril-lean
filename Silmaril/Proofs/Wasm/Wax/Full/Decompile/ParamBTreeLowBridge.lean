module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridge.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElabFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs

@[expose] public section

/-! # Proofs: from elaboration's typed `BTree` to `BTree.LowTyped`

See `Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridge.Thms` for the statements.
* `noHints_of_reloc` is by induction on `BTree.Shaped`. Each node's `relocInstr` equality gives
  `relocHints l h = relocHints l {}`, hence empty hints (`isEmpty_of_relocHints`). A block's body
  goes through `relocBlock` and `relocInstrs`.
* `lowTyped_typedAt` is by induction on `BTree.Shaped`. An operator's left operand is typed
  `ival t` because its value cell lies in the `T`-region of the store (`valType_cell`,
  `find_bounds`).
* `elabFuncWith_bTree_lowTyped` composes these with #9453's `elabFuncWith_bTree`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeLowBridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem isEmpty_of_relocHints (l : Loc) (h : Hints) (e : relocHints l h = relocHints l {}) :
    Lower.Hints.isEmpty h = true := by
  obtain ⟨b, f, g⟩ := h
  simp only [relocHints, Option.map_none, Hints.mk.injEq, Option.map_eq_none_iff] at e
  simp [Lower.Hints.isEmpty, e.1, e.2.1, e.2.2]

theorem noHints_of_reloc (l : Loc) {t : Silmaril.Wasm.IntType} {e : BTree} {i : Instr Loc}
    (hs : BTree.Shaped t e i) (h : relocInstr l i = relocInstr l (e.wax t)) : e.NoHints i := by
  induction hs with
  | «local» k x info hints hx =>
    simp only [relocInstr, BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Instr.mk.injEq] at h
    exact isEmpty_of_relocHints l hints h.2.2
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    simp only [BTree.wax, binBody, hop, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr,
      relocDesc, Instr.mk.injEq, InstrDesc.binOp.injEq] at h
    exact ⟨isEmpty_of_relocHints l hints h.2.2, iha h.1.2.1, ihb h.1.2.2⟩
  | rot o a b m finfo fhints ia ib info hints hop hm ha hb iha ihb =>
    simp only [BTree.wax, binBody, hop, Convert.method, Convert.mk, Instr.noLoc, Instr.ofDesc,
      relocInstr, relocDesc, relocInstrs, Instr.mk.injEq, InstrDesc.call.injEq,
      InstrDesc.structGet.injEq, List.cons.injEq] at h
    exact ⟨iha h.1.1.1.1, ihb h.1.2.1⟩
  | blk e ie bl info hints he ihe =>
    simp only [BTree.wax, Convert.mk, Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc,
      relocInstr, relocDesc, relocBlock, relocInstrs, Instr.mk.injEq, InstrDesc.block.injEq,
      Located.mk.injEq, List.cons.injEq] at h
    exact ⟨isEmpty_of_relocHints l hints h.2.2, ihe h.1.2.2.1.1⟩

/-- A typed instruction whose one cell lies in a `T`-region of the store has type `ival t`. -/
theorem valType_cell (T : Typing) (t : Silmaril.Wasm.IntType) (base : Nat)
    (hi : StoreInv T.store base ⟨Convert.numType (.int t), none⟩) (ti : TypedInstr) (c : Nat)
    (hc : ti.info.cells = #[c]) (hb : base ≤ c) (hlt : c < T.store.nodes.size) :
    T.valType? ti = some (ival t) := by
  have hfb := find_bounds T.store base _ hi c hb hlt
  simp only [Typing.valType?, Typing.types, hc]
  cases t <;> simp [Typing.unpack, hfb.2.2, ival, InferredType.default?, Convert.numType]

theorem lowTyped_typedAt (T : Typing) (t : Silmaril.Wasm.IntType) (base : Nat)
    (hi : StoreInv T.store base ⟨Convert.numType (.int t), none⟩) {e : BTree} {i : Instr Loc}
    (hs : BTree.Shaped t e i) (hh : e.NoHints i) (k : Nat) (hbase : base ≤ k)
    (hsize : k + e.cells ≤ T.store.nodes.size) :
    BTree.LowTyped T t e (e.typedAt i k) := by
  induction hs generalizing k with
  | «local» k' x info hints hx =>
    exact .param k' x _ hints hx hh
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    obtain ⟨hh0, hha, hhb⟩ := hh
    simp only [BTree.cells] at hsize
    have hr := BTree.cell_range a k
    exact .bin o a b op _ _ _ hints hop hh0
      (valType_cell T t base hi _ (a.cell k) (BTree.typedAt_cells ha k) (by omega) (by omega))
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cells) (by omega) (by omega))
  | rot o a b m finfo fhints ia ib info hints hop hm ha hb iha ihb =>
    obtain ⟨hha, hhb⟩ := hh
    simp only [BTree.cells] at hsize
    have hr := BTree.cell_range a k
    exact .rot o a b m _ _ _ _ {} {} hop hm rfl
      (valType_cell T t base hi _ (a.cell k) (BTree.typedAt_cells ha k) (by omega) (by omega))
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cells) (by omega) (by omega))
  | blk e ie bl info hints he ihe =>
    obtain ⟨hh0, hhe⟩ := hh
    simp only [BTree.cells] at hsize
    exact .blk e _ bl _ hints hh0 (ihe hhe (k + 1) (by omega) (by omega))

/-- **Function level.** `elabFuncWith_bTree_of_reloc`'s typed body is `LowTyped` under any typing
whose store is the elaborated store. -/
theorem elabFuncWith_bTree_lowTyped (fr : List (String × String × Bool)) (cd : Bool)
    (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType) (e : BTree) (he : e.NoRot = true)
    (hd : e.depth ≤ 99999) (loc l : Loc) (i : Instr Loc)
    (hi : relocInstr l i = relocInstr l (e.wax t))
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      (∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩))) ∧
      ∀ info : TypeInfo, BTree.LowTyped ⟨st, info⟩ t e (e.typedAt i 3) := by
  have hsh := BTree.shaped_of_reloc l t e he i hi
  obtain ⟨st, hrun, hsz, hinv, hpre⟩ :=
    elabFuncWith_bTree fr cd fenv t hsh hd loc x0 x1 hx0 hx1
  exact ⟨st, hrun, hsz, hinv, hpre, fun info =>
    lowTyped_typedAt ⟨st, info⟩ t 3 hinv hsh (noHints_of_reloc l hsh hi) 3 (Nat.le_refl _)
      (by simp only; omega)⟩

/-- **Function level, every tree** (rotations included). -/
theorem elabFuncWith_bTree_lowTyped_all (fr : List (String × String × Bool)) (cd : Bool)
    (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType) (e : BTree)
    (hd : e.depth ≤ 99999) (loc l : Loc) (i : Instr Loc)
    (hi : relocInstr l i = relocInstr l (e.wax t))
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      (∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩))) ∧
      ∀ info : TypeInfo, BTree.LowTyped ⟨st, info⟩ t e (e.typedAt i 3) := by
  have hsh := BTree.shaped_of_reloc_all l t e i hi
  obtain ⟨st, hrun, hsz, hinv, hpre⟩ :=
    elabFuncWith_bTree fr cd fenv t hsh hd loc x0 x1 hx0 hx1
  exact ⟨st, hrun, hsz, hinv, hpre, fun info =>
    lowTyped_typedAt ⟨st, info⟩ t 3 hinv hsh (noHints_of_reloc l hsh hi) 3 (Nat.le_refl _)
      (by simp only; omega)⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeLowBridge

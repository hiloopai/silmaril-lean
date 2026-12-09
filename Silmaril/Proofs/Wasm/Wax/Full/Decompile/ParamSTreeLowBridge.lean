module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowBridge.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeTypedLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWax.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

/-! # Proofs: from elaboration's typed `STree` to `STree.LowTyped`

See `Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowBridge.Thms` for the statements. Both are by
induction on `STree.Shaped`, following `BTreeLowBridge`:
* `noHints_of_reloc`: each node's `relocInstr` equality gives `relocHints l h = relocHints l {}`,
  hence empty hints (`isEmpty_of_relocHints`, restated here). Block bodies and branches go through
  `relocBlock` and `relocInstrs`.
* `lowTyped_typedAt`: an operator's left operand is typed `i32` because its value cell lies in the
  `i32`-region of the store (`valType_cell`, from `find_bounds`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowBridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem isEmpty_of_relocHints (l : Loc) (h : Hints) (e : relocHints l h = relocHints l {}) :
    Lower.Hints.isEmpty h = true := by
  obtain ⟨b, f, g⟩ := h
  simp only [relocHints, Option.map_none, Hints.mk.injEq, Option.map_eq_none_iff] at e
  simp [Lower.Hints.isEmpty, e.1, e.2.1, e.2.2]

theorem noHints_of_reloc (l : Loc) {e : STree} {i : Instr Loc}
    (hs : STree.Shaped e i) (h : relocInstr l i = relocInstr l e.wax) : e.NoHints i := by
  induction hs with
  | «local» k x info hints hx =>
    simp only [relocInstr, STree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Instr.mk.injEq] at h
    exact isEmpty_of_relocHints l hints h.2.2
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    simp only [STree.wax, binBody, hop, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr,
      relocDesc, Instr.mk.injEq, InstrDesc.binOp.injEq] at h
    exact ⟨isEmpty_of_relocHints l hints h.2.2, iha h.1.2.1, ihb h.1.2.2⟩
  | rot o a b m finfo fhints ia ib info hints hop hm ha hb iha ihb =>
    simp only [STree.wax, binBody, hop, Convert.method, Convert.mk, Instr.noLoc, Instr.ofDesc,
      relocInstr, relocDesc, relocInstrs, Instr.mk.injEq, InstrDesc.call.injEq,
      InstrDesc.structGet.injEq, List.cons.injEq] at h
    exact ⟨iha h.1.1.1.1, ihb h.1.2.1⟩
  | blk e ie bl info hints he ihe =>
    simp only [STree.wax, Convert.mk, Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc,
      relocInstr, relocDesc, relocBlock, relocInstrs, Instr.mk.injEq, InstrDesc.block.injEq,
      Located.mk.injEq, List.cons.injEq] at h
    exact ⟨isEmpty_of_relocHints l hints h.2.2, ihe h.1.2.2.1.1⟩
  | ite c a b ic ia ib tl el info hints hc ha hb ihc iha ihb =>
    simp only [STree.wax, Convert.mk, Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc,
      relocInstr, relocDesc, relocBlock, relocOptBlock, relocInstrs, Instr.mk.injEq,
      InstrDesc.if_.injEq, Located.mk.injEq, List.cons.injEq, Option.some.injEq] at h
    exact ⟨isEmpty_of_relocHints l hints h.2.2, ihc h.1.2.2.1, iha h.1.2.2.2.1.1.1,
      ihb h.1.2.2.2.2.1.1⟩

/-- A typed instruction whose one cell lies in the `i32`-region of the store has type `i32`. -/
theorem valType_cell (T : Typing) (base : Nat)
    (hi : StoreInv T.store base ⟨Convert.numType (.int .i32), none⟩) (ti : TypedInstr) (c : Nat)
    (hc : ti.info.cells = #[c]) (hb : base ≤ c) (hlt : c < T.store.nodes.size) :
    T.valType? ti = some (ival .i32) := by
  have hfb := find_bounds T.store base _ hi c hb hlt
  simp only [Typing.valType?, Typing.types, hc]
  simp [Typing.unpack, hfb.2.2, ival, InferredType.default?, Convert.numType]

theorem lowTyped_typedAt (T : Typing) (base : Nat)
    (hi : StoreInv T.store base ⟨Convert.numType (.int .i32), none⟩) {e : STree} {i : Instr Loc}
    (hs : STree.Shaped e i) (hh : e.NoHints i) (k : Nat) (hbase : base ≤ k)
    (hsize : k + e.cells ≤ T.store.nodes.size) :
    STree.LowTyped T e (e.typedAt i k) := by
  induction hs generalizing k with
  | «local» k' x info hints hx =>
    exact .param k' x _ hints hx hh
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    obtain ⟨hh0, hha, hhb⟩ := hh
    simp only [STree.cells] at hsize
    have hr := STree.cell_range a k
    exact .bin o a b op _ _ _ hints hop hh0
      (valType_cell T base hi _ (a.cell k) (STree.typedAt_cells ha k) (by omega) (by omega))
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cells) (by omega) (by omega))
  | rot o a b m finfo fhints ia ib info hints hop hm ha hb iha ihb =>
    obtain ⟨hha, hhb⟩ := hh
    simp only [STree.cells] at hsize
    have hr := STree.cell_range a k
    exact .rot o a b m _ _ _ _ {} {} hop hm rfl
      (valType_cell T base hi _ (a.cell k) (STree.typedAt_cells ha k) (by omega) (by omega))
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cells) (by omega) (by omega))
  | blk e ie bl info hints he ihe =>
    obtain ⟨hh0, hhe⟩ := hh
    simp only [STree.cells] at hsize
    exact .blk e _ bl _ hints hh0 (ihe hhe (k + 1) (by omega) (by omega))
  | ite c a b ic ia ib tl el info hints hc ha hb ihc iha ihb =>
    obtain ⟨hh0, hhc, hha, hhb⟩ := hh
    simp only [STree.cells] at hsize
    exact .ite c a b _ _ _ tl el _ hints hh0 (ihc hhc k hbase (by omega))
      (iha hha (k + c.cells + 1) (by omega) (by omega))
      (ihb hhb (k + c.cells + 1 + a.cells) (by omega) (by omega))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowBridge

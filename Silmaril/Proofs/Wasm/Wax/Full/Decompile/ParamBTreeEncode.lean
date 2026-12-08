module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeEncode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleLocals.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Defs

@[expose] public section

/-! # Proofs: `bMod` is an `XTrees` module, and it encodes

* `code_toX`: the embedding has the `ETree` code.
* `bMod_eq_x`: `bMod t e` is `xtreesModL [("run", btFn t e)]`, the same type, function and
  export.
* `xtypesOk_b`: the module passes `xtypesOkL`, since every tree types to `int t`.
* `xBound_toX`: `xBound (e.toX t) = e.encBound`.
* `encodeModule_b`: the merged `xtreesModL_encodeModule_ok_of_xtypesOkL` with:
  * the type and export bounds evaluated (constants);
  * the locals premise discharged from the code bound (`XTreeModuleLocals`);
  * the code bound `xModCodeBound = e.encBound + 16`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeEncodeP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem code_toX (t : IntType) : ∀ e : BTree, (e.toX t).code = (e.toE t).code
  | .local k => rfl
  | .bin o a b => by simp [BTree.toX, BTree.toE, XTree.code, ETree.code, code_toX t a, code_toX t b]
  | .blk e => by simp [BTree.toX, BTree.toE, XTree.code, ETree.code, code_toX t e]

theorem bMod_eq_x (t : IntType) (e : BTree) : bMod t e = xtreesModL [("run", btFn t e)] := by
  have hc : (btFn t e).toB.code = (e.toE t).code := by
    simp [XFnL.toB, btFn, code_toX]
  unfold bMod etreesMod etreesModL xtreesModL bfnMod
  simp only [embedL, EFn.toL, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, hc]
  rfl

theorem ty_toX (t : IntType) (sigs : List NumSig) : ∀ e : BTree,
    (e.toX t).ty? [.int t, .int t] sigs = some (.int t)
  | .local k => by
    rcases k with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · omega
  | .bin o a b => by simp [BTree.toX, XTree.ty?, ty_toX t sigs a, ty_toX t sigs b]
  | .blk e => by simp [BTree.toX, XTree.ty?, ty_toX t sigs e]

theorem xtypesOk_b (t : IntType) (e : BTree) : xtypesOkL [("run", btFn t e)] = true := by
  simp [xtypesOkL, btFn, ty_toX]

theorem xBound_toX (t : IntType) : ∀ e : BTree, xBound (e.toX t) = e.encBound
  | .local k => rfl
  | .bin o a b => by simp [BTree.toX, xBound, BTree.encBound, xBound_toX t a, xBound_toX t b]
  | .blk e => by simp [BTree.toX, xBound, BTree.encBound, xBound_toX t e]

theorem codeBound_b (t : IntType) (e : BTree) :
    xModCodeBound [("run", btFn t e)] = e.encBound + 16 := by
  simp [xModCodeBound, xCodeEntryBound, localsBound, xsetsBound, btFn, xBound_toX]; omega

theorem encodeModule_b (t : IntType) (e : BTree) (hb : e.encBound + 16 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod t e) = .ok bs := by
  rw [bMod_eq_x]
  refine xtreesModL_encodeModule_ok_of_bounds_xtypesOkL _ (xtypesOk_b t e)
    (by simp [xModTypeBound, xTypeEntryBound, btFn]) ?_ (by rw [codeBound_b]; exact hb)
  simp [xModExportBound, xExportEntryBound]; decide

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeEncodeP

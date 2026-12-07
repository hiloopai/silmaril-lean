module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlock

@[expose] public section

/-! # Proofs: the shared all-`i32` `if` model -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopModel

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem iMod_eq (c a b : BTree) : iMod c a b = treeMod .i32 (iteTopCode .i32 c a b) := rfl

theorem decompile_i (c a b : BTree) : Convert.decompile (iMod c a b) = .ok (iAst c a b) :=
  decompile_etreesMod _ (by simp [iFns]) (by simp [iFns])
    (by intro p hp; simp [iFns] at hp; subst hp; simp)
    (by simp [iFns, typesOk, typesOkL, embedL, EFn.toL, ETree.bodyTy?, ETree.ty?,
      EBlockP.ty_toE])

theorem textCore_renderModule_itLowered (c a b : BTree) (hc : c.blockDepth ≤ 29)
    (ha : a.blockDepth ≤ 28) (hb : b.blockDepth ≤ 28) :
    ∃ txt, Wat.renderModule .plain (itLowered c a b) = .ok txt ∧
      CoreWat.textCore txt = some (iMod c a b) := by
  rw [iMod_eq]
  exact textCore_renderModule_iteTop .i32 c a b hc ha hb

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopModel

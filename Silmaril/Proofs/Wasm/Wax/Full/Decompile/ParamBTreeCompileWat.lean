module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.Thms

@[expose] public section

/-! # Proofs: production `compileWat` on the rotation-free block subprofile -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeCompileWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Conditions

theorem occInstr_btwax (t : Silmaril.Wasm.IntType) : ∀ e : BTree, occInstr (e.wax t) = []
  | .local _ => by
    simp [BTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | .bin o a b => by
    simp only [BTree.wax, binBody]
    split <;> simp [Convert.mk, Convert.method, Instr.noLoc, Instr.ofDesc, occInstr, occDesc,
      occInstrs, occInstr_btwax t a, occInstr_btwax t b]
  | .blk e => by
    simp [BTree.wax, Convert.mk, Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc, occInstr,
      occDesc, occBlock, occInstrs, occInstr_btwax t e]

theorem occModule_bAst (t : Silmaril.Wasm.IntType) (e : BTree) : occModule (bAst t e) = [] := by
  rw [ast_b]
  simp [boundModuleAst, Convert.L, Located.noLoc, occModule, occLocatedFields,
    occLocatedField, occField, occInstrs, occInstr_btwax, occAttrs, occAttr, Convert.stringAttr,
    occOptInstr, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]

theorem compileWat_render_bAst (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ str, Convert.decompile (bMod t e) = .ok (bAst t e) ∧ Render.render (bAst t e) = .ok str ∧
      Pipeline.compileWat {} .plain str.toUTF8 =
        (Wat.renderModule .plain (btLowered t e)).mapError .encode := by
  obtain ⟨str, p, hdec, hren, hp, hsame⟩ := sourcePrefix_noRot t e hr
  exact ⟨str, hdec, hren, compileWat_of_parse_lower hp
    (openConds_of_sameUpToLoc hsame (occModule_bAst t e)) (lowerBT_of t e hr hd p hsame)⟩

theorem compileWat_readback_bt (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth + 2 ≤ Lower.dispatchFuel) (hw : e.blockDepth ≤ 29) :
    ∃ str txt, Convert.decompile (bMod t e) = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧
      Pipeline.compileWat {} .plain str.toUTF8 = .ok txt ∧
      CoreWat.textCore txt = some (bMod t e) := by
  obtain ⟨str, hdec, hren, hc⟩ := compileWat_render_bAst t e hr hd
  obtain ⟨txt, hrm, hrb⟩ := textCore_renderModule_btLowered t e hw
  rw [hrm] at hc
  exact ⟨str, txt, hdec, hren, hc, hrb⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeCompileWat

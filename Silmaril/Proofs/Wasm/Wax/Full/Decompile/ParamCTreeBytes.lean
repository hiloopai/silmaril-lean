module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms

@[expose] public section

/-! # Proofs: byte entry and bytes → WAT → Core for constant trees -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeBytesP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem withinLocalsLimit (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (treeMod t c.code) := by
  simp [Silmaril.Wasm.Binary.Core.WithinLocalsLimit, treeMod]

theorem readback {t : Silmaril.Wasm.IntType} {c : CTree t} {bytes : ByteArray}
    (hb : Convert.decompileBytes bytes = .ok (ctreeAst t c))
    (hd : c.toK.elabDepth ≤ 99998) :
    ∃ a s, Convert.decompileBytes bytes = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (ctreeWaxText t c) ∧
      CoreWat.textCore (ctreeWaxText t c) = some (treeMod t c.code) := by
  obtain ⟨a, s, hdec, hr, hc, hx⟩ :=
    decompile_compileWat_readback_ctree_of_lowerCTree t c (lowerCTree_of t c hd)
  rw [decompile_ctreeMod] at hdec
  cases hdec
  exact ⟨_, s, hb, hr, hc, hx⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeBytesP

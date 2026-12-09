module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Binary.Core.Readback.Thms

@[expose] public section

/-! # Proofs: the block subprofile from bytes back to Core

* `withinLocalsLimit_b`: `bMod t e` declares no locals, so it is within the production decoder's
  locals limit.
* `bytes_compileCore_of_decompileBytes`: once production `decompileBytes` returns `bAst t e`, the
  remaining production stages return `bMod t e`: render, `parseString` (`sourcePrefix_noRot`),
  `RoundTrip.compileCore` (`compileCore_eq`, `lowerBT_of`, `resolveToCore_btLowered`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeBytesP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem withinLocalsLimit_b (t : Silmaril.Wasm.IntType) (e : BTree) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (bMod t e) := by
  simp [Silmaril.Wasm.Binary.Core.WithinLocalsLimit, bMod, etreesMod, etreesModL, embedL,
    EFn.toL]

theorem bytes_compileCore_of_decompileBytes {t : Silmaril.Wasm.IntType} {e : BTree}
    {bytes : ByteArray} (hb : Convert.decompileBytes bytes = .ok (bAst t e))
    (hr : e.NoRot = true) (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
    ∃ str p, Convert.decompileBytes bytes = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧ parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (bMod t e) := by
  obtain ⟨str, p, -, hrend, hp, hsame⟩ := sourcePrefix_noRot t e hr
  refine ⟨str, p, hb, hrend, hp, ?_⟩
  rw [compileCore_eq, lowerBT_of t e hr hd p hsame]
  exact resolveToCore_btLowered t e

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeBytesP

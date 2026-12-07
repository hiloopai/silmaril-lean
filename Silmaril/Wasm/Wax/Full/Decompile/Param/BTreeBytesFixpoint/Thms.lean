module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytes.Thms

@[expose] public section

/-! # The rotation-free `BTree` exact-bytes fixpoint

For every rotation-free `bMod t e` within the bounds below, the production chain from the
encoder's bytes back to the encoder's bytes closes. The stages are explicit:
1. the production encoder writes `bs` (`bMod_encodeModule_ok`, `BTreeEncode`);
2. production `Convert.decompileBytes` reads `bs` as `bAst t e` (`decompileBytes_bMod_of_encoded`);
3. production `Render.render` renders it as `str`;
4. production `parseString` parses `str` to `p`;
5. production `RoundTrip.compileCore` returns **`bMod t e`** (`bytes_compileCore_bt_of_encoded`);
6. re-encoding that module gives the **same** bytes `bs`.

Step 6 is deterministic re-encoding of the proved-recovered module, so it is the encoder's
equation from step 1, not an assumption about the output.

**Bounds, all explicit:**
* `e.NoRot`;
* the shared fuel bound `e.depth + 2 ≤ Lower.dispatchFuel` (elaboration and lowering);
* the encoder's code-section bound `e.encBound + 16 < 2 ^ 32`.

**Scope.** These are encoder-produced bytes only. No other `Encodes` form of the module is claimed
to re-encode to itself; the decoder accepts every form, and the encoder writes one. The round trip
is structural, through production's own stages. There is no semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The `BTree` exact-bytes fixpoint**, within the fuel and encoder bounds. -/
theorem bMod_bytes_fixpoint (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth + 2 ≤ Lower.dispatchFuel) (hb : e.encBound + 16 < 2 ^ 32) :
    ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod t e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧ parseString str = .ok p ∧
      ∃ m, RoundTrip.compileCore p = .ok m ∧ m = bMod t e ∧
        Silmaril.Wasm.Binaryen.Exe.encodeModule? m = .ok bs := by
  obtain ⟨bs, henc⟩ := bMod_encodeModule_ok t e hb
  obtain ⟨str, p, hdec, hr', hp, hc⟩ := bytes_compileCore_bt_of_encoded henc hr hd
  exact ⟨bs, str, p, henc, hdec, hr', hp, bMod t e, hc, rfl, henc⟩

/-- **Kernel-checked instances** on `bRight`, `bBody` and `bRep`. -/
theorem bMod_bytes_fixpoint_representatives :
    (∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod .i64 bRight) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (bAst .i64 bRight) ∧
      Render.render (bAst .i64 bRight) = .ok str ∧ parseString str = .ok p ∧
      ∃ m, RoundTrip.compileCore p = .ok m ∧ m = bMod .i64 bRight ∧
        Silmaril.Wasm.Binaryen.Exe.encodeModule? m = .ok bs) ∧
    (∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod .i32 bBody) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (bAst .i32 bBody) ∧
      Render.render (bAst .i32 bBody) = .ok str ∧ parseString str = .ok p ∧
      ∃ m, RoundTrip.compileCore p = .ok m ∧ m = bMod .i32 bBody ∧
        Silmaril.Wasm.Binaryen.Exe.encodeModule? m = .ok bs) ∧
    (∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod .i32 bRep) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (bAst .i32 bRep) ∧
      Render.render (bAst .i32 bRep) = .ok str ∧ parseString str = .ok p ∧
      ∃ m, RoundTrip.compileCore p = .ok m ∧ m = bMod .i32 bRep ∧
        Silmaril.Wasm.Binaryen.Exe.encodeModule? m = .ok bs) :=
  ⟨bMod_bytes_fixpoint _ _ (by decide) (by decide) (by decide),
    bMod_bytes_fixpoint _ _ (by decide) (by decide) (by decide),
    bMod_bytes_fixpoint _ _ (by decide) (by decide) (by decide)⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param

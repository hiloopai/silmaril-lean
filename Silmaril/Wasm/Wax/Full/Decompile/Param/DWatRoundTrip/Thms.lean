module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DCompileWat.Thms

/-! # The declared-local Wax → WAT image

This composes merged results only:
* `decompile_d` (`DFn`);
* `compileWat_render_d` and `dMod_canonicalReadback` (`DCompileWat`, #9402);
* `renderModule_dLowered` (`DWatLayout`, #9406);
* `textCore_renderModule_dLowered` (`DWatModule`).

**The theorem** (`compileWat_textCore_d`). Under `lowerD_of`'s bounds (every write's tree
rotation-free with `depth ≤ 99997`), five production stages chain:
* `Convert.decompile` of `dMod f` gives the AST `xtreesAstL [("run", f.toX)]`;
* `Render.render` gives some source `s`;
* `Pipeline.compileWat {} .plain` on `s.toUTF8` succeeds with some text;
* `CoreWat.textCore` reads that text back as exactly `dMod f`;
* `dMod f` round-trips through canonical Core WAT.

This is structural text read-back of the declared-local family only. It is not validation or
semantics, and it says nothing about other Wax images or arbitrary input text.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The declared-local WAT image**: decompile, render, `compileWat` and `textCore`, all
production, return `dMod f`, which round-trips through canonical Core WAT. -/
theorem compileWat_textCore_d (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) :
    ∃ s text, Convert.decompile (dMod f) = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok text ∧
      CoreWat.textCore text = some (dMod f) ∧
      Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (dMod f) = some (dMod f) := by
  obtain ⟨s, hr, hc⟩ := compileWat_render_d f hwr hwd
  obtain ⟨chunks, -, -, hl⟩ := renderModule_dLowered f
  refine ⟨s, dWatText f chunks, decompile_d f, hr, ?_, textCore_renderModule_dLowered f hl,
    dMod_canonicalReadback f⟩
  rw [hc, hl]
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param

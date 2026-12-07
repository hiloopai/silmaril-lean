module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyWat.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLWatRoundTrip

/-! # The `LFn` Wax → WAT image

`LFn` is one exported `run : (t, t) → t` with `nl` declared locals. Its writes and value are
operator trees whose leaves may read **any** local, a parameter or a declared local. This file
composes `LTreeWatBody` (the body: printer lines, tokens and source read) with `BodyWat` (layout,
reader and module read-back for the shared shell) and the `LFn` lowering (#9424).

**Named-WAT read-back** (`textCore_renderModule_lLowered`). For every `LFn`, whatever text Wax's
native printer returns on `lLowered f` (it succeeds), production `CoreWat.textCore` reads it as
exactly `lMod f`. There is no premise beyond `LFn`'s own bound.

**The `compileWat` seam** (`compileWat_render_l`). The decompiled AST has no conditions, and
production `compileWat {} .plain` on its rendering is Wax's native printer on `lLowered f`.

**Canonical Core** (`lMod_canonicalReadback`). `lMod f` round-trips through canonical Core WAT.

**The image** (`compileWat_textCore_l`). Five production stages chain: decompile, render,
`compileWat`, `textCore` back to exactly `lMod f`, then canonical read-back. The bounds are
exactly `lowerL_of`'s:
* every write's tree rotation-free with `depth ≤ 99997`;
* the value tree rotation-free with `depth ≤ 99999`.

This is structural text read-back of the `LFn` family only. It is not validation or semantics,
and it is not a claim about other Wax images or arbitrary input text.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- **Named-WAT read-back** of the `LFn` model's native text. -/
theorem textCore_renderModule_lLowered (f : LFn) {s : String}
    (hs : Wat.renderModule .plain (lLowered f) = .ok s) :
    CoreWat.textCore s = some (lMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LWatRoundTrip.textCore_renderModule_lLowered f hs

/-- **No conditions** in the decompiled `LFn` AST. -/
theorem occModule_lAst (f : LFn) : occModule (xtreesAstL [("run", f.toX)]) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LWatRoundTrip.occModule_lAst f

/-- **The `compileWat` seam**: production `compileWat` on the rendered AST is the native printer
on `lLowered f`. -/
theorem compileWat_render_l (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) (her : f.e.NoRot) (hed : f.e.depth ≤ 99999) :
    ∃ s, Render.render (xtreesAstL [("run", f.toX)]) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (lLowered f)).mapError .encode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LWatRoundTrip.compileWat_render_l f hwr hwd her hed

/-- **Canonical Core WAT read-back** of every `LFn` module. -/
theorem lMod_canonicalReadback (f : LFn) :
    Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (lMod f) = some (lMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LWatRoundTrip.lMod_canonicalReadback f

/-- **The `LFn` WAT image**: decompile, render, `compileWat` and `textCore`, all production,
return `lMod f`, which round-trips through canonical Core WAT. -/
theorem compileWat_textCore_l (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) (her : f.e.NoRot) (hed : f.e.depth ≤ 99999) :
    ∃ s text, Convert.decompile (lMod f) = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok text ∧
      CoreWat.textCore text = some (lMod f) ∧
      Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (lMod f) = some (lMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LWatRoundTrip.compileWat_textCore_l f hwr hwd her hed

end Silmaril.Wasm.Wax.Full.Decompile.Param

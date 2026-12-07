module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDCompileWat

/-! # Production `compileWat` on the rendered declared-local profile, and canonical Core

The declared-local profile is `DFn`: one exported `run : (t, t) → t`, with `nl` declared locals,
writes of operator trees to any local, and a result read. It is the first increment of its
Wax → WAT image.

**No conditions** (`occModule_dAst`). The decompiled AST `xtreesAstL [("run", f.toX)]` has no
conditional annotations, for every `f`.

**The seam** (`compileWat_render_d`). The decompiled AST renders to some source `s`. Production
`Pipeline.compileWat {} .plain` on `s.toUTF8` is then exactly Wax's native `.plain` printer on the
explicit lowered module, `(Wat.renderModule .plain (dLowered f)).mapError .encode`. This composes
merged results:
* `sourcePrefix_d` (render, then parse up to locations);
* `lowerD_of` (production lowering of every such parse is `dLowered f`);
* the shared seam `compileWat_of_parse_lower`.

The bounds are `lowerD_of`'s: every write's tree is rotation-free with `depth ≤ 99997`.

**Canonical Core** (`dMod_canonicalReadback`). Every `DFn` function is in `XTree.InNumeric`, so
the Core module `dMod f` round-trips exactly through canonical Core WAT
(`xtreesModL_numeric_canonicalReadback`). There is no extra bound.

**Not claimed here.** The text `Wat.renderModule .plain (dLowered f)` produces, that it succeeds,
and its `CoreWat.textCore` read-back to `dMod f` are the next increment. No validation or semantic
claim is made, and no production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- **No conditions** in the decompiled declared-local AST. -/
theorem occModule_dAst (f : DFn) : occModule (xtreesAstL [("run", f.toX)]) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DCompileWat.occModule_dAst f

/-- **Production `compileWat` on the rendered profile** is the native `.plain` printer on the
explicit lowered module. -/
theorem compileWat_render_d (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) :
    ∃ s, Render.render (xtreesAstL [("run", f.toX)]) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 =
        (Wat.renderModule .plain (dLowered f)).mapError .encode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DCompileWat.compileWat_render_d f hwr hwd

/-- **Every declared-local function is in `XTree.InNumeric`.** -/
theorem dFn_inNumeric (f : DFn) : f.toX.InNumeric = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DCompileWat.dFn_inNumeric f

/-- **Canonical Core WAT read-back** of every declared-local module. -/
theorem dMod_canonicalReadback (f : DFn) :
    Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (dMod f) = some (dMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DCompileWat.dMod_canonicalReadback f

end Silmaril.Wasm.Wax.Full.Decompile.Param

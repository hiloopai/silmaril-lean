module

import Silmaril.Wasm.Wax.Full.Decompile.Param.DCompileWat.Thms
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # Executable regression tests: `compileWat` on the declared-local profile

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs.
* **The seam's two sides agree** on an `i32` sample with two declared locals and an `i64` sample
  with none. Production `compileWat {} .plain` on the rendered decompiled AST equals
  `Wat.renderModule .plain (dLowered f)` (the theorem `compileWat_render_d`).
* **The next increment's statement holds on these samples:** `CoreWat.textCore` of that text is
  `dMod f`, and `dMod f` reads back canonically. The `textCore` step is evidence only; it is not
  proved in this file.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.DCompileWatTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def f0 : DFn :=
  ⟨.i64, 0, [(⟨0, by decide⟩, .bin .mul (.param 0) (.param 1))], ⟨0, by decide⟩, by decide,
    by decide⟩

def f2 : DFn :=
  ⟨.i32, 2, [(⟨2, by decide⟩, .bin .add (.param 0) (.param 1)), (⟨3, by decide⟩, .param 0)],
    ⟨3, by decide⟩, by decide, by decide⟩

def seam (f : DFn) : Bool :=
  match Render.render (xtreesAstL [("run", f.toX)]), Wat.renderModule .plain (dLowered f) with
  | .ok s, .ok w => (Pipeline.compileWat {} .plain s.toUTF8).toOption == some w
  | _, _ => false

def textCoreOk (f : DFn) : Bool :=
  match Wat.renderModule .plain (dLowered f) with
  | .ok w => (CoreWat.textCore w).map reprStr == some (reprStr (dMod f))
  | .error _ => false

#guard seam f0
#guard seam f2
#guard textCoreOk f0
#guard textCoreOk f2
#guard (Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (dMod f2)).map reprStr ==
  some (reprStr (dMod f2))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.DCompileWatTests

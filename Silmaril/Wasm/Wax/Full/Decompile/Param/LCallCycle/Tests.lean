module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycle.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Tests
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycle.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Tests

/-! # Checks: `LCallCycle` on `LCallValid`'s `good` instance

`good` has two mutually recursive `i32` functions, `f` with one declared local and `g` with none.
* `decompile_good`: a kernel-checked instance of `decompileBytes_render_lcAst` with every premise
  discharged, the same way as `LCallBytesTests.decode_render_good` (whose `hcode_good` and
  `multiNames_good` are reused).
* `#guard` (interpreter only): the full production chain on the rendered text (render,
  `parseBytes`, `toOutput`, `outputBytes`, `decompileBytes`) returns a module whose `repr` equals
  `lcAst good`'s. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycleTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValidTests
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytesTests
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

/-- **Source text to bytes and back to WAX** at this instance, every premise discharged. -/
theorem decompile_good : ∃ s p b, Render.render (lcAst good) = .ok s ∧
    parseBytes s.toUTF8 = .ok p ∧ SameUpToLoc p (lcAst good) ∧
    Pipeline.toOutput {} p = .ok (lcOutput good) ∧ Binary.outputBytes (lcOutput good) = .ok b ∧
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod good) ∧
    Convert.decompileBytes b = .ok (lcAst good) :=
  LCallCycle.decompileBytes_render_lcAst good typed_good (by decide) (by decide) (by decide)
    (by decide)
    (by rw [show (funcContent (lcPayload good)).length = 3 by kernel_rfl]; decide)
    (by rw [show (exportContent (lcPayload good)).length = 9 by kernel_rfl]; decide) hcode_good
    (by rw [multiNames_good, show (nameContentBytes namesGood true).length = 58 by kernel_rfl]
        decide)

/-- Production render, parse, pipeline and writer, then `Convert.decompileBytes`. -/
def decompiled (fs : List (String × LCFn)) : Option (Module Loc) :=
  match Render.render (lcAst fs) with
  | .error _ => none
  | .ok s => match parseBytes s.toUTF8 with
    | .error _ => none
    | .ok p => match Pipeline.toOutput {} p with
      | .error _ => none
      | .ok o => match Binary.outputBytes o with
        | .error _ => none
        | .ok b => (Convert.decompileBytes b).toOption

#guard (decompiled good).map (fun m => reprStr m) == some (reprStr (lcAst good))

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycleTests

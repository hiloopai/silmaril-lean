module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwBytes

@[expose] public section

/-! # Byte entry for the parameter-write subprofile

The byte direction for `pwMod t ws e` (#8875's named subprofile: two same-width integer
parameters, `local.set` writes of operator trees, an operator-tree value).

* `decompileBytes_of_encoded_decompile` is generic. If production `decompile` accepts a module,
  the module is within the decoder's locals limit, and the certified encoder writes it, then
  production `decompileBytes` on those bytes returns the same AST. The reader side is the
  existing public reader canonicity (`Binary.Core.decode?_encodeModule?`) and the input stage
  (`Input.ofBytes_complete`). Validity follows from `decompile` succeeding
  (`valid_of_decompile`).
* `decompileBytes_pwMod_of_encoded` instantiates it for every `t ws e` with #8875's
  `decompile_pw`. The locals limit holds because the profile declares no locals. The
  remaining hypothesis is encoder success. Its proof for the whole profile, under an explicit
  `u32` size bound, is a separate follow-up.
* `pwRep_encodeModule` and `pwRep_decompileBytes`: the representative
  `run(x_0: i32, x_1: i32) -> i32 { x_0 = x_0 + x_1; x_0; }`, whose encoder output is the
  kernel-checked byte list `pwRepBytes`. They take no hypotheses.

Scope: decompile from bytes only. This says nothing about recompilation, lowering or
semantic equivalence. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Production `decompile` accepts only valid modules. -/
theorem valid_of_decompile {m : Silmaril.Wasm.Module} {d : Module Loc}
    (h : Convert.decompile m = .ok d) : Validation.ModuleValid m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwBytes.valid_of_decompile h

/-- **Generic byte bridge.** Encoder bytes of a module within the locals limit decompile to
whatever production `decompile` returns on the module. -/
theorem decompileBytes_of_encoded_decompile {m : Silmaril.Wasm.Module} {d : Module Loc}
    {bs : List UInt8} (hdec : Convert.decompile m = .ok d)
    (hmax : Silmaril.Wasm.Binary.Core.WithinLocalsLimit m)
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? m = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok d :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwBytes.decompileBytes_of_encoded_decompile hdec hmax henc

/-- The subprofile declares no locals. -/
theorem pwMod_withinLocalsLimit (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree))
    (e : OpTree) : Silmaril.Wasm.Binary.Core.WithinLocalsLimit (pwMod t ws e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwBytes.pwMod_withinLocalsLimit t ws e

/-- **The subprofile from bytes**, for every `t ws e`, given encoder success. -/
theorem decompileBytes_pwMod_of_encoded {t : Silmaril.Wasm.IntType} {ws : List (Fin 2 × OpTree)}
    {e : OpTree} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t ws e)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwBytes.decompileBytes_pwMod_of_encoded henc

/-- The representative's encoder output. -/
def pwRepBytes : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 7, 1, 96, 2, 127, 127, 1, 127, 3, 2, 1, 0, 7, 7, 1, 3, 114,
   117, 110, 0, 0, 10, 13, 1, 11, 0, 32, 0, 32, 1, 106, 33, 0, 32, 0, 11]

/-- **Representative, encoder:** the production encoder writes exactly `pwRepBytes`. -/
theorem pwRep_encodeModule :
    Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod .i32 pwRepWrites pwRepValue) =
      .ok pwRepBytes :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwBytes.pwRep_encodeModule

/-- **Representative, bytes:** production `decompileBytes` on `pwRepBytes` gives the expected
AST. -/
theorem pwRep_decompileBytes :
    Convert.decompileBytes ⟨pwRepBytes.toArray⟩ =
      .ok (xtreesAstL [("run", pwFn .i32 pwRepWrites pwRepValue)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwBytes.pwRep_decompileBytes

end Silmaril.Wasm.Wax.Full.Decompile.Param

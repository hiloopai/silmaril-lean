module

import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeValid.Thms

/-! # Wax's validator on the nested `STree` payload: a representative

The tree `if x_0 { do i32 { if x_1 { x_0 } else { x_0.rotl(x_1) } } } else { x_1 }` has an `if`
inside a block inside an `if` branch, and a rotation. Its resolved output is accepted by Wax's
validator with and without custom descriptors, and resolution followed by validation succeeds at
the pipeline's options. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeValidTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter

/-- The representative tree. -/
abbrev eV : STree :=
  .ite (.local 0) (.blk (.ite (.local 1) (.local 0) (.bin .rotl (.local 0) (.local 1)))) (.local 1)

example : Validate.checkModule (stOut eV).payload false = .ok := checkModule_stPayload eV false
example : Validate.checkModule (stOut eV).payload true = .ok := checkModule_stPayload eV true

example : Resolve.module_ (Pipeline.resolveOptions {}) (oneFuncLowered .i32 (stTcode eV)) =
      .ok (stOut eV) ∧ Pipeline.validate true (stOut eV) = .ok () :=
  resolve_validate_stLowered {} true eV

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeValidTests

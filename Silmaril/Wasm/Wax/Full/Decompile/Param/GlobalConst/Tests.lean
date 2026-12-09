module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Verify.Kernel.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # The representative `b = 42`

* **Proofs.** The exact 44 encoder bytes, which are the #8913 sample's. The production decoder
  reads them back to `gConstI32 42` (`kernel_rfl`), and production `decompileBytes` on them gives
  `gConstAst 42`.
* **Executable checks, not proofs.**
  - Production render prints `const g_0: i32 = 42;` and `fn f_0: t_0() -> i32 { g_0; }`.
  - The full parser accepts that text.
  - Production `RoundTrip.compileCore` on the parsed module gives a module that the encoder
    writes to the same 44 bytes.

  These are run checks of the source pipeline. They are not a compile-back theorem. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def gBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
   1, 5, 1, 0x60, 0, 1, 0x7F,
   3, 2, 1, 0,
   6, 6, 1, 0x7F, 0x00, 0x41, 42, 0x0B,
   7, 7, 1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00,
   0x0A, 6, 1, 4, 0x00, 0x23, 0x00, 0x0B]

theorem g42_bytes :
    (Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 42)).toOption = some gBytes := by
  decide +kernel

theorem g42_decode :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨gBytes.toArray⟩ = .ok (gConstI32 42) := by
  kernel_rfl

theorem g42_decompileBytes : Convert.decompileBytes ⟨gBytes.toArray⟩ = .ok (gConstAst 42) :=
  gConstI32_decompileBytes_of_decode 42 g42_decode

/-- The rendered source of `gConstAst 42`. -/
meta def g42Source : Option String :=
  match Render.render (gConstAst 42) with
  | .ok s => some s
  | .error _ => none

#guard g42Source ==
  some "type t_0 = fn() -> i32;\nconst g_0: i32 = 42;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    g_0;\n}\n"

/-- Render, parse and `compileCore`, then re-encode. -/
meta def g42Recompiled : Option (List UInt8) :=
  match Render.render (gConstAst 42) with
  | .error _ => none
  | .ok s => match parseString s with
    | .error _ => none
    | .ok p => match RoundTrip.compileCore p with
      | .error _ => none
      | .ok m => (Silmaril.Wasm.Binaryen.Exe.encodeModule? m).toOption

#guard g42Recompiled == some gBytes

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstTests

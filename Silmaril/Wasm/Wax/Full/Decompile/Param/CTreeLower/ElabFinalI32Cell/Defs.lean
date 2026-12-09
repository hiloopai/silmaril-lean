module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-! The final result check after the production constant setup and literal dispatch. Setup creates
return cell `0` with concrete `i32`; the `.int` dispatcher creates produced cell `1` with
`InferredType.number`. Final `checkValues` checks `#[1]` against `#[0]`, settling cell `1` to
concrete `i32`. The theorem consumes an arbitrary production `Config`, `ModuleEnv`, location and
state whose store has this post-dispatch shape. Unary negation returns its inner numeric cell, so
the negative path has the same input store shape. -/

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

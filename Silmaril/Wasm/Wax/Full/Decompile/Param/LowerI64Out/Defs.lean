module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs

@[expose] public section

/-! # The lowered `i64` constant template

`constI64Lowered s` is the expected text module of the `i64` constant template whose constant
has text `s`. It has two fields:
* the final type `t_0 = [] → [i64]`;
* the function `f_0` of that type, with index and inline signature, no locals, the body
  `i64.const s`, the export `run` and no priority.

It is the `i64` analogue of `constLowered` (`Param/Compile/Defs.lean`).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered function field with constant text `s`. -/
def constI64FuncField (s : String) : Target.Text.ModuleField :=
  .func (some "f_0") (some (.id "t_0"), some { params := #[], results := #[.i64] }) []
    [.const (.i64 s)] ["run"] none

/-- The lowered `i64` template with constant text `s`. -/
def constI64Lowered (s : String) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[], results := #[.i64] },
            supertype := none, final := true, descriptor := none, describes := none })],
        constI64FuncField s ] }

end Silmaril.Wasm.Wax.Full.Decompile.Param

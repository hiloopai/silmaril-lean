module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs

@[expose] public section

/-! # The explicit lowered target of the immutable `i32` constant-global module

`gConstLowered s` is an explicit text-level target module for `gConstAst b` (`GlobalConst`,
#8919), with literal text `s`:
```
(type $t_0 (func (result i32)))
(global $g_0 i32
  i32.const s
)
(func $f_0 (export "run") (type $t_0) (result i32)
  global.get $g_0
)
```
It is `constLowered s` with one immutable `i32` global `g_0`, initialized to `i32.const s`, and a
function body that reads it. It is a **model** of production lowering's output on
`gConstAst b`, at `s = Literal.intSpelling b`. `GlobalConstResolve.Tests` checks the agreement
executably on samples. No lowering theorem is stated or claimed.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered constant-global template with literal text `s`. -/
def gConstLowered (s : String) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[], results := #[.i32] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .global (some "g_0") ⟨false, .i32⟩ [.const (.i32 s)] [],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[], results := #[.i32] })
          []
          [.globalGet (.id "g_0")]
          ["run"]
          none ] }

end Silmaril.Wasm.Wax.Full.Decompile.Param

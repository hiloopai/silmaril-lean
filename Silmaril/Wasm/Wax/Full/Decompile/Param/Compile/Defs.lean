module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

@[expose] public section

/-! # The resolve-and-project stage of `RoundTrip.compileCore`

`resolveToCore` is the part of `RoundTrip.compileCore` after lowering: `Resolve.module_` with
default options, then `Bridge.toCoreModule`. It has the same sequencing and the same error
message, so `RoundTrip.compileCore p` is `Lower.lowerModule p >>= resolveToCore`
(`compileCore_eq`, definitionally).

`constLowered s` is the production lowering's output on the constant template whose literal has
text `s`: the shared definition of the lowered template. The lowering lane checked it against
the actual `Lower.lowerModule` output, constructor by constructor (#8417, comment 7455660456), and
does not define a competing one. It is proof-free. The lowering lane's proofs may import it, but
production lowering does not. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `Resolve.module_ {}` then the Core projection, as in `RoundTrip.compileCore`. -/
def resolveToCore (t : Target.Text.Module) : Except String Silmaril.Wasm.Module := do
  let o ← Resolve.module_ {} t
  match Bridge.toCoreModule o.payload with
  | .ok (w, _) => pure w
  | .error _ => throw "resolved module is outside the Core projection"

/-- The lowered constant template with literal text `s`: one final type `t_0 = [] → [i32]` and the
function `f_0` of that type (index and inline signature), with no locals, body `i32.const s`,
export `run` and no priority. -/
def constLowered (s : String) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[], results := #[.i32] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[], results := #[.i32] })
          []
          [.const (.i32 s)]
          ["run"]
          none ] }

end Silmaril.Wasm.Wax.Full.Decompile.Param

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Call.Defs

/-! # Nested generated calls: size, and the call statement

`LexInt.GenCall` is a generated name `x_k`, or a direct call `f_j(a₁, …, aₖ)` whose arguments are
again generated calls, at any depth. `gcSize` counts its names. `cStmt g` is the call (or name)
as a `FnBodyRoundTrip.BodyStmt`:
* its instruction is `g.wax`;
* its text is `g.text`;
* its kinds are `g.kinds`;
* its fuel is `8 * gcSize g + 2`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

mutual
/-- The number of names in a generated call. -/
def gcSize : GenCall → Nat
  | .var _ => 1
  | .call _ args => gcArgsSize args + 1

/-- The number of names in a list of arguments. -/
def gcArgsSize : List GenCall → Nat
  | [] => 0
  | a :: r => gcSize a + gcArgsSize r
end

/-- A generated call (or name) as a function-body statement. -/
def cStmt (g : GenCall) : BodyStmt := ⟨g.wax, g.text, g.kinds, 8 * gcSize g + 2⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse

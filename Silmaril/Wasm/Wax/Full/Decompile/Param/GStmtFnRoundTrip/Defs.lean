module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Defs

/-! # Generated supported statements as function-body statements

`gStmt t s` is the generated statement `s : GStmt` (`BStmtText`) as a `FnBodyRoundTrip.BodyStmt`:
* its instruction is `(s.toB).wax t`;
* its text is `s.text t`;
* its kinds are `(s.toB).kinds t` without the final `;`;
* its fuel is `(s.toB).fuel`.

The generated statements are:
* flat calls `f_j(x_k, …)`;
* `let x_k: T = e`;
* `x_k = e`;
* `return e`;
* `return x_k`;
* operator-tree statements.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

/-- A generated statement as a function-body statement. -/
def gStmt (t : IntType) (s : GStmt) : BodyStmt :=
  ⟨(s.toB).wax t, s.text t, ((s.toB).kinds t).dropLast, (s.toB).fuel⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip

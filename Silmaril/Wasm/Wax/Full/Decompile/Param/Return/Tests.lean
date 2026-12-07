module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Return.Defs
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Return.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Executable regression tests: a trailing `return`

These `#guard`s run production `Convert.decompile` and `Render.render`. They are executable
evidence on samples, not proofs; `reifiesR_return` is the theorem.

* A body `x_0 + x_1` followed by `return` decompiles and renders as `return x_0 + x_1;`.
* The same body without `return` renders as the trailing value `x_0 + x_1;`, so the guard
  distinguishes the two. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ReturnTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

def modOf (body : List Silmaril.Wasm.Instr) : Silmaril.Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[.num (.int .i32), .num (.int .i32)], [.num (.int .i32)]⟩⟩]⟩]
    funcs := [Func.mk ⟨⟨0, by decide⟩⟩ [] body]
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

def renderOf (m : Silmaril.Wasm.Module) : Option String :=
  match Convert.decompile m with
  | .ok a => match Render.render a with
    | .ok s => some s
    | .error _ => none
  | .error _ => none

def addBody : List Silmaril.Wasm.Instr :=
  [.localGet ⟨⟨0, by decide⟩⟩, .localGet ⟨⟨1, by decide⟩⟩, .intBinOp .i32 .add]

#guard renderOf (modOf (addBody ++ [.return_])) ==
  some "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    return x_0 + x_1;\n}\n"
#guard renderOf (modOf addBody) != renderOf (modOf (addBody ++ [.return_]))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.ReturnTests

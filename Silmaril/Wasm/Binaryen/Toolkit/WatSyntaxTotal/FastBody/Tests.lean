module

import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FastBody.Defs
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FastBody.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # Executable regression tests: fast-path bodies

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `FastBody.fastFunctionsExports_canonicalReadback`.
* A module whose body mixes the families inside one `loop`:
  - `select` with `global.get`/`global.set`;
  - `br_if` with `nop`, `drop` and `unreachable`;
  - a direct `return_call` in an `if` arm;
  - `return`.

  It is in neither `ReturnCallBody` nor `CallGlobal`, and it reads back exactly through the
  canonical fast path and production `canonicalReadback?` (compared by `repr`).
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.FastBodyTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def i32 : ValType := .num (.int .i32)

def ds : List NumericDecl := [([i32], [i32])]

def f0 : Func :=
  ⟨⟨0⟩, [], [
    .loop .empty [
      .nop,
      .globalGet ⟨0⟩, .localGet ⟨0⟩, .localGet ⟨0⟩, .select none, .globalSet ⟨0⟩,
      .localGet ⟨0⟩, .drop,
      .localGet ⟨0⟩, .intTestOp .i32 .eqz, .brIf ⟨0⟩,
      .localGet ⟨0⟩,
      .if_ .empty [.localGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .sub, .returnCall ⟨0⟩]
        [.unreachable]],
    .globalGet ⟨0⟩, .return_]⟩

def sample : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule ds [] []
    [⟨⟨.var, i32⟩, [.intConst .i32 0]⟩] [f0] [⟨"f", .func ⟨0⟩⟩]

#guard match Wat.moduleSyntax? sample with
  | some x => (Wat.parseCanonicalWith? .extended x).map reprStr == some (reprStr sample)
  | none => false
#guard (canonicalReadback? sample).map reprStr == some (reprStr sample)

end

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.FastBodyTests

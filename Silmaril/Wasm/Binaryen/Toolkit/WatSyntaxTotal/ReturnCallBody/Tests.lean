module

import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ReturnCallBody.Defs
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ReturnCallBody.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # Executable regression tests: tail-call bodies

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `ReturnCallBody.returnCallFunctionsExports_canonicalReadback`.
* A module mixing direct `return_call` with untyped `select` and numeric instructions is read
  back exactly. `return_call` appears at the end of a body, inside both arms of an `if`, and
  inside a `block`. Both the canonical fast path `parseCanonicalWith?` and
  `canonicalReadback?` read it (compared by `repr`).
* **Every index.** The sequence `return_call 4294967295` reads back as `.returnCall` of the
  largest 32-bit index.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ReturnCallBodyTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total Silmaril.Formats.SExpEncoding

def i32 : ValType := .num (.int .i32)

def ds : List NumericDecl := [([i32], [i32])]

def even : Func :=
  ⟨⟨0⟩, [i32], [.localGet ⟨0⟩, .intTestOp .i32 .eqz,
    .if_ (.value i32) [.intConst .i32 1, .intConst .i32 0, .localGet ⟨0⟩, .select none]
      [.localGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .sub, .returnCall ⟨1⟩],
    .localSet ⟨1⟩, .localGet ⟨1⟩]⟩

def odd : Func :=
  ⟨⟨0⟩, [], [.localGet ⟨0⟩, .intTestOp .i32 .eqz,
    .if_ (.value i32) [.intConst .i32 0]
      [.block (.value i32) [.localGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .sub,
        .returnCall ⟨0⟩]],
    .returnCall ⟨0⟩]⟩

def sample : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule ds [] [] [] [even, odd]
    [⟨"even", .func ⟨0⟩⟩, ⟨"odd", .func ⟨1⟩⟩]

#guard match Wat.moduleSyntax? sample with
  | some x => (Wat.parseCanonicalWith? .extended x).map reprStr == some (reprStr sample)
  | none => false
#guard (canonicalReadback? sample).map reprStr == some (reprStr sample)

#guard (parseInstructionsFuel? 3 [.atom (.sym "return_call"), .atom (.sym "4294967295")]).map
  reprStr == some (reprStr [Instr.returnCall ⟨4294967295⟩])

end

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ReturnCallBodyTests

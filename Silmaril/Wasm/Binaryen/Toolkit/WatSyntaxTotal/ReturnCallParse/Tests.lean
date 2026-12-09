module

import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs

/-! # Executable regression tests: the canonical parser's direct `return_call` arm

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs.
* **Old canonical modules are unchanged.** A `return_call`-free numeric module is still read by
  the canonical fast path `parseCanonicalWith?`, reprints exactly and round-trips through
  `canonicalReadback?`.
* **`return_call` on the fast path.** A module with `return_call` at top level, inside a `block`
  and inside both arms of an `if` is now read by the canonical fast path, under the extended and
  the legacy policy. The result reprints to exactly the same tree, and `canonicalReadback?`
  returns the module.
* **The fallback is preserved.** On the same canonical tree, the `Source.module?` fallback still
  returns the module, so both paths agree on these samples.
* **Indirect calls keep their gate.** The sequence `return_call_indirect 0 (type 0)` is read
  under the extended policy only, as before.
* **Malformed sequences are rejected.** A bare `return_call`, `return_call` with a non-index
  argument, and `return_call` with a list argument do not parse.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ReturnCallParseTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total Silmaril.Formats.SExpEncoding

def i32 : ValType := .num (.int .i32)

/-- The fast path with policy `p` reads `m`'s tree back as `m`, which reprints to the tree. -/
def fastPathWith (p : CanonicalPolicy) (m : Module) : Bool :=
  match moduleSyntax? m with
  | some x => match parseCanonicalWith? p x with
    | some m' => reprStr m' == reprStr m && moduleSyntax? m' == some x
    | none => false
  | none => false

def fastPath : Module → Bool := fastPathWith .extended

/-- The `Source.module?` fallback, alone, reads `m`'s tree back as `m`. -/
def fallback (m : Module) : Bool :=
  match moduleSyntax? m with
  | some x => (Source.module? x).map (reprStr ·.val) == some (reprStr m)
  | none => false

def readsBack (m : Module) : Bool := (canonicalReadback? m).map reprStr == some (reprStr m)

/-- A `return_call`-free numeric module. -/
def old : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32], [i32]), ([], [i32])] [] [] []
    [⟨⟨0⟩, [], [.localGet ⟨0⟩, .call ⟨1⟩, .intBinOp .i32 .add]⟩, ⟨⟨1⟩, [], [.intConst .i32 7]⟩]
    [⟨"f", .func ⟨0⟩⟩, ⟨"g", .func ⟨1⟩⟩]

#guard fastPath old
#guard readsBack old

/-- Direct `return_call` at top level, inside a `block` and inside both `if` arms. -/
def tail : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32], [i32])] [] [] []
    [⟨⟨0⟩, [], [.localGet ⟨0⟩,
      .if_ (.value i32) [.localGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .sub, .returnCall ⟨1⟩]
        [.block (.value i32) [.intConst .i32 0, .returnCall ⟨1⟩]],
      .returnCall ⟨0⟩]⟩,
     ⟨⟨0⟩, [], [.localGet ⟨0⟩, .returnCall ⟨0⟩]⟩]
    [⟨"even", .func ⟨0⟩⟩, ⟨"odd", .func ⟨1⟩⟩]

#guard fastPath tail
#guard fastPathWith {} tail
#guard readsBack tail
#guard fallback tail
#guard fallback old

-- `return_call_indirect` keeps its `indirectCalls` gate: legacy policy no, extended policy yes.
def indirectSeq : List SExp :=
  [.atom (.sym "return_call_indirect"), .atom (.sym "0"),
    listOf [.atom (.sym "type"), .atom (.sym "0")]]

#guard (parseInstructionsFuel? 10 indirectSeq {}).isNone
#guard (parseInstructionsFuel? 10 indirectSeq .extended).map reprStr ==
  some (reprStr [Instr.returnCallIndirect ⟨0⟩ ⟨0⟩])

-- Malformed sequences.
#guard (parseInstructionsFuel? 10 [.atom (.sym "return_call")]).isNone
#guard (parseInstructionsFuel? 10 [.atom (.sym "return_call"), .atom (.sym "bogus")]).isNone
#guard (parseInstructionsFuel? 10 [.atom (.sym "return_call"), listOf [.atom (.sym "type")]]).isNone

end

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ReturnCallParseTests

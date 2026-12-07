module

import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs

/-! # Executable regression tests: the canonical parser's untyped `select` arm

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* **Old canonical profiles are unchanged.** A `select`-free numeric module (the
  `NumericBody` sample) is still read by the canonical fast path `parseCanonicalWith?`. It
  reprints exactly and round-trips through `canonicalReadback?`.
* **Untyped `select` on the fast path.** A module with `select` at top level, inside a `block`
  and inside both arms of an `if` is now read by the canonical fast path. The result reprints
  to exactly the same tree, and `canonicalReadback?` returns the module.
* **Typed `select` still reaches the fallback.** A `select (result i32)` makes the canonical
  fast path fail. `parseSupported?` still recovers the original Core module through its
  `Source.module?` fallback, result immediate included.
* **Malformed sequences are rejected.** `select` followed by a stray atom, or by a malformed
  `(result …)` list, does not parse.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.SelectParseTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total Silmaril.Formats.SExpEncoding

def i32 : ValType := .num (.int .i32)
def i64 : ValType := .num (.int .i64)
def f64 : ValType := .num (.float .f64)

/-- The canonical fast path reads `m`'s tree back as `m`, and `m` reprints to the same tree. -/
def fastPath (m : Module) : Bool :=
  match moduleSyntax? m with
  | some x => match parseCanonicalWith? .extended x with
    | some m' => reprStr m' == reprStr m && moduleSyntax? m' == some x
    | none => false
  | none => false

def fastPathFails (m : Module) : Bool :=
  match moduleSyntax? m with
  | some x => (parseCanonicalWith? .extended x).isNone
  | none => false

def readsBack (m : Module) : Bool := (canonicalReadback? m).map reprStr == some (reprStr m)

/-- A `select`-free numeric module. -/
def old : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([f64, i64], [i32]), ([i32], [i64])] [] [] []
    [⟨⟨0⟩, [i32], [.localGet ⟨0⟩, .floatUnOp .f64 .sqrt, .floatConst .f64 0x4000000000000000,
      .floatRelOp .f64 .lt, .if_ (.value i32) [.localGet ⟨1⟩, .convert .wrap]
        [.block (.value i32) [.localGet ⟨1⟩, .intTestOp .i64 .eqz]], .call ⟨1⟩, .convert .wrap]⟩,
     ⟨⟨1⟩, [], [.localGet ⟨0⟩, .convert (.extend .signed)]⟩]
    [⟨"f0", .func ⟨0⟩⟩, ⟨"f1", .func ⟨1⟩⟩]

#guard fastPath old
#guard readsBack old

/-- Untyped `select`, at top level, inside a `block` and inside both `if` arms. -/
def nested : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32, i32], [i32])] [] [] []
    [⟨⟨0⟩, [], [.localGet ⟨0⟩, .localGet ⟨1⟩, .localGet ⟨0⟩, .select none,
      .block (.value i32) [.intConst .i32 1, .intConst .i32 2, .localGet ⟨1⟩, .select none],
      .localGet ⟨0⟩,
      .if_ (.value i32) [.intConst .i32 3, .intConst .i32 4, .localGet ⟨1⟩, .select none]
        [.intConst .i32 5, .intConst .i32 6, .localGet ⟨0⟩, .select none],
      .select none]⟩]
    [⟨"sel", .func ⟨0⟩⟩]

#guard fastPath nested
#guard readsBack nested

/-- A typed `select (result i32)`. -/
def typed : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32], [i32])] [] [] []
    [⟨⟨0⟩, [], [.localGet ⟨0⟩, .intConst .i32 1, .localGet ⟨0⟩, .select (some [i32])]⟩]
    [⟨"typed", .func ⟨0⟩⟩]

#guard fastPathFails typed
#guard match moduleSyntax? typed with
  | some x => (parseSupported? x).map reprStr == some (reprStr typed)
  | none => false

-- Malformed sequences.
#guard (parseInstructionsFuel? 10 [.atom (.sym "select"), .atom (.sym "bogus")]).isNone
#guard (parseInstructionsFuel? 10
  [.atom (.sym "select"), listOf [.atom (.sym "result"), .atom (.sym "bogus")]]).isNone
#guard (parseInstructionsFuel? 10 [.atom (.sym "select"), .atom (.sym "local.get")]).isNone

end

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.SelectParseTests

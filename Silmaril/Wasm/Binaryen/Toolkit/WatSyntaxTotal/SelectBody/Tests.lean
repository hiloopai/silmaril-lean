module

import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectBody.Defs
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectBody.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # Executable regression tests: select bodies

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `SelectBody.selectFunctionsExports_canonicalReadback`.
* A module mixing untyped `select` with numeric instructions is read back exactly. `select`
  appears at top level, after a call, inside a `block` and inside both arms of an `if`. The
  canonical fast path `parseCanonicalWith?` reads it, and so does `canonicalReadback?`
  (compared by `repr`).
* **Typed `select` is outside the profile.** A `select (result i32)` makes the canonical fast
  path fail. `canonicalReadback?` returns the module through `parseSupported?`'s
  `Source.module?` fallback; that is executable only, and nothing is proved about it here.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.SelectBodyTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def i32 : ValType := .num (.int .i32)
def f64 : ValType := .num (.float .f64)

def ds : List NumericDecl := [([i32, f64], [i32]), ([], [i32])]

def f0 : Func :=
  ⟨⟨0⟩, [f64], [.localGet ⟨0⟩, .intConst .i32 7, .localGet ⟨1⟩, .floatConst .f64 0,
    .floatRelOp .f64 .gt, .select none,
    .call ⟨1⟩, .localGet ⟨0⟩, .intTestOp .i32 .eqz, .select none,
    .block (.value i32) [.localGet ⟨2⟩, .floatUnOp .f64 .neg, .localGet ⟨2⟩, .localGet ⟨0⟩,
      .select none, .convert (.truncSat .f64 .i32 .signed)],
    .if_ (.value i32) [.intConst .i32 1, .intConst .i32 2, .localGet ⟨0⟩, .select none]
      [.intConst .i32 3, .intConst .i32 4, .localGet ⟨0⟩, .select none],
    .select none]⟩

def f1 : Func := ⟨⟨1⟩, [], [.intConst .i32 0]⟩

def sample : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule ds [] [] [] [f0, f1]
    [⟨"sel", .func ⟨0⟩⟩, ⟨"zero", .func ⟨1⟩⟩]

#guard match Wat.moduleSyntax? sample with
  | some x => (Wat.parseCanonicalWith? .extended x).map reprStr == some (reprStr sample)
  | none => false
#guard (canonicalReadback? sample).map reprStr == some (reprStr sample)

-- Typed `select`: outside the profile, the fast path fails, the fallback recovers the module.
def typed : Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32], [i32])] [] [] []
    [⟨⟨0⟩, [], [.localGet ⟨0⟩, .intConst .i32 1, .localGet ⟨0⟩, .select (some [i32])]⟩]
    [⟨"typed", .func ⟨0⟩⟩]

#guard match Wat.moduleSyntax? typed with
  | some x => (Wat.parseCanonicalWith? .extended x).isNone
  | none => false
#guard (canonicalReadback? typed).map reprStr == some (reprStr typed)

end

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.SelectBodyTests

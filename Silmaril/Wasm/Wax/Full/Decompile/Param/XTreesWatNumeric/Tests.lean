module

import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric.Defs
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs

/-! # Executable regression tests: the added `XTrees` instruction families

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `XTreesWatNumeric.xtreesModL_numeric_canonicalReadback`.
* A sample using a float comparison, `eqz`, float unary operators, integer unary operators
  (including a sign extension) and conversions is in `XTree.InNumeric` and reads back exactly
  through production `canonicalReadback?` (compared by `repr`).
* A `select` function is outside `XTree.InNumeric`. With the canonical parser's untyped
  `select` arm (`SelectParse`), the canonical fast path reads it back exactly, and so does
  `canonicalReadback?`. This is executable evidence only; it is not proved here.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatNumericTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def g0 : XFnL :=
  { sig := ([.float .f64, .int .i64], .int .i32), locals := [.int .i32],
    sets := [(2, .iun .i32 .popcnt (.cvt .wrap (.local 1)))],
    body := .bin .i32 .add
      (.fcmp .f64 .lt (.funop .f64 .sqrt (.local 0)) (.flt .f64 0x4000000000000000))
      (.eqz .i64 (.iun .i64 (.extend .i32) (.local 1))) }

def g1 : XFnL :=
  { sig := ([.int .i32], .float .f32), locals := [], sets := [],
    body := .funop .f32 .neg (.cvt (.convert .i32 .f32 .signed) (.local 0)) }

def sample : List (String × XFnL) := [("mix", g0), ("conv", g1)]

#guard sample.all fun p => p.2.InNumeric
#guard sample.all fun p => decide (NameOK p.1)
#guard (canonicalReadback? (xtreesModL sample)).map reprStr == some (reprStr (xtreesModL sample))

/-- Outside the slice: `select`. -/
def gSel : XFnL :=
  { sig := ([.int .i32], .int .i32), locals := [], sets := [],
    body := .sel (.local 0) (.int .i32 1) (.local 0) }

#guard !gSel.InNumeric
#guard match Wat.moduleSyntax? (xtreesModL [("sel", gSel)]) with
  | some x => (Wat.parseCanonicalWith? .extended x).map reprStr ==
      some (reprStr (xtreesModL [("sel", gSel)]))
  | none => false
#guard (canonicalReadback? (xtreesModL [("sel", gSel)])).map reprStr ==
  some (reprStr (xtreesModL [("sel", gSel)]))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatNumericTests

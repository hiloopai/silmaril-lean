module

import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatSelect.Defs
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatSelect.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs

/-! # Executable regression tests: `XTrees` with `select`

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `XTreesWatSelect.xtreesModL_select_canonicalReadback`.
* A sample with `select` nested in its operands, inside a `block`, inside an `if` arm, in a
  `local.set` write and under numeric operators is in `XTree.InSelect`. It reads back exactly
  through the canonical fast path and through production `canonicalReadback?` (compared by
  `repr`).
* **The printer-name bound still applies.** A `select` whose operand uses `i32.extend32_s`
  (`iun .i32 (.extend .i32)`, no production name) is outside `XTree.InSelect`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatSelectTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def g0 : XFnL :=
  { sig := ([.int .i32, .float .f64], .int .i32), locals := [.int .i32],
    sets := [(2, .sel (.int .i32 7) (.local 0) (.fcmp .f64 .gt (.local 1) (.flt .f64 0)))],
    body := .bin .i32 .add
      (.block (.int .i32) (.sel (.local 2) (.int .i32 0) (.eqz .i32 (.local 0))))
      (.ite (.int .i32) (.local 0)
        (.sel (.int .i32 1) (.int .i32 2) (.sel (.local 0) (.local 2) (.local 0)))
        (.cvt (.truncSat .f64 .i32 .signed) (.local 1))) }

def g1 : XFnL :=
  { sig := ([.int .i32], .int .i32), locals := [], sets := [],
    body := .sel (.call 0 [.local 0, .flt .f64 0x4000000000000000]) (.local 0) (.local 0) }

def sample : List (String × XFnL) := [("sel", g0), ("call", g1)]

#guard sample.all fun p => p.2.InSelect
#guard sample.all fun p => decide (NameOK p.1)
#guard match Wat.moduleSyntax? (xtreesModL sample) with
  | some x => (Wat.parseCanonicalWith? .extended x).map reprStr ==
      some (reprStr (xtreesModL sample))
  | none => false
#guard (canonicalReadback? (xtreesModL sample)).map reprStr == some (reprStr (xtreesModL sample))

/-- Outside the slice: an unnamed integer unary operator under `select`. -/
def gOut : XFnL :=
  { sig := ([.int .i32], .int .i32), locals := [], sets := [],
    body := .sel (.iun .i32 (.extend .i32) (.local 0)) (.local 0) (.local 0) }

#guard !gOut.InSelect

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatSelectTests

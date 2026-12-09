module

import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWat.Defs
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWat.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs

/-! # Executable regression tests: `XTrees` through canonical Binaryen WAT

These `#guard`s run in the interpreter. They are executable evidence on a sample, not proofs; the
general statement is `XTreesWat.xtreesModL_canonicalReadback`. The sample is a two-function
`XTrees` module in the `CallInstr` slice:
* mixed `i32`/`i64` parameters and a declared `f64` local;
* a `local.set` write;
* an `if` on an integer comparison;
* a direct call with `i64` operands;
* a `block` around a `local.tee`.

It is in the slice, its names are `NameOK`, and production `canonicalReadback?` returns it
exactly (compared by `repr`). A function using `eqz` is outside the slice (`XFnL.InCall` is
false); nothing is claimed about it here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def f0 : XFnL :=
  { sig := ([.int .i32, .int .i64], .int .i32), locals := [.float .f64],
    sets := [(2, .flt .f64 0x3FF8000000000000)],
    body := .ite (.int .i32) (.icmp .i32 (.lt .signed) (.local 0) (.int .i32 7))
      (.call 1 [.local 1, .int .i64 3])
      (.block (.int .i32) (.tee 0 (.bin .i32 .add (.local 0) (.int .i32 1)))) }

def f1 : XFnL :=
  { sig := ([.int .i64, .int .i64], .int .i32), locals := [], sets := [],
    body := .icmp .i64 .eq (.local 0) (.local 1) }

def sample : List (String × XFnL) := [("run", f0), ("cmp", f1)]

#guard sample.all fun p => p.2.InCall
#guard sample.all fun p => decide (NameOK p.1)
#guard (canonicalReadback? (xtreesModL sample)).map reprStr == some (reprStr (xtreesModL sample))

/-- Outside the slice: `eqz`. -/
def fEqz : XFnL :=
  { sig := ([.int .i32], .int .i32), locals := [], sets := [], body := .eqz .i32 (.local 0) }

#guard !fEqz.InCall

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatTests

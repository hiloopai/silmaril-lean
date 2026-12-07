module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: the folded text

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statements are in `KTreesFoldedText.Thms`. For each sample below, the production reader
gives exactly `ktreesFoldedDoc fs`, and `CoreWat.textCore` gives `ktreesMod fs` (compared by
`repr`):
* the mixed-width sample;
* the empty profile;
* a non-ASCII, quoted, escaped and control-character export name with a nested call.

The printed text of the sample is pinned. A folded call outside the function names is rejected.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedTextTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding.Wat

def readsBack (fs : List (String × KFn)) : Bool :=
  sexpWatFullExec? .core3 (ktreesFoldedWatText fs) == some (ktreesFoldedDoc fs) &&
    (CoreWat.textCore (ktreesFoldedWatText fs)).map reprStr == some (reprStr (ktreesMod fs))

#guard readsBack ktreesSample
#guard readsBack []
#guard readsBack [("hé\"\\\n😀", ⟨.i64, .call 1 (.param 1) (.lit 5)⟩),
  ("g", ⟨.i64, .bin .sub (.param 0) (.call 0 (.lit 1) (.bin .rotr (.param 1) (.lit 2)))⟩)]

#guard ktreesFoldedWatText ktreesSample ==
  "(type $t_0 (func (param i32 i32) (result i32)))\n" ++
  "(type $t_1 (func (param i64 i64) (result i64)))\n" ++
  "(func $f_0 (export \"f\") (type $t_0)\n" ++
  "  (param $x_0 i32) (param $x_1 i32) (result i32)\n" ++
  "  (call $f_1 (local.get $x_0) (i32.const 7))\n)\n" ++
  "(func $f_1 (export \"g\") (type $t_0)\n" ++
  "  (param $x_0 i32) (param $x_1 i32) (result i32)\n" ++
  "  (i32.rotl (local.get $x_1) (i32.const -3))\n)\n" ++
  "(func $f_2 (export \"h\") (type $t_1)\n" ++
  "  (param $x_0 i64) (param $x_1 i64) (result i64)\n" ++
  "  (i64.add (call $f_2 (local.get $x_0) (local.get $x_1)) (i64.const -1))\n)\n"

-- A folded call to `$f_1` with only `$f_0` in scope is rejected by `textCore`.
#guard (CoreWat.textCore (ktreesFoldedWatText [("f", ⟨.i32, .call 1 (.param 0) (.param 1)⟩)]))
  |>.isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedTextTests

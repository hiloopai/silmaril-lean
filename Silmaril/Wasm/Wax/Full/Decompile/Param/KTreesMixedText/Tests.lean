module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedText.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedText.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: the mixed text

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statements are in `KTreesMixedText.Thms`. For the all-flat, all-folded and root-flat
plans, the production reader gives exactly `ktreesMixedDoc P fs`, and `CoreWat.textCore` gives
`ktreesMod fs` (compared by `repr`). That holds on the sample and on a non-ASCII, escaped export
name. The root-flat text of the sample is pinned. A folded out-of-range call under a flat operator
is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedTextTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding.Wat

def rootFlat {t : IntType} : (c : KTree t) → KMix c
  | .bin o a b => .bin o (.fold a) (.fold b)
  | .call j a b => .call j (.fold a) (.fold b)
  | c => .fold c

def readsBack (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) : Bool :=
  sexpWatFullExec? .core3 (ktreesMixedWatText P fs) == some (ktreesMixedDoc P fs) &&
    (CoreWat.textCore (ktreesMixedWatText P fs)).map reprStr == some (reprStr (ktreesMod fs))

def unicodeFs : List (String × KFn) :=
  [("hé\"\\\n😀", ⟨.i64, .call 1 (.param 1) (.lit 5)⟩),
   ("g", ⟨.i64, .bin .sub (.param 0) (.call 0 (.lit 1) (.bin .rotr (.param 1) (.lit 2)))⟩)]

#guard readsBack (fun f => KMix.flat f.2) ktreesSample
#guard readsBack (fun f => KMix.fold f.2) ktreesSample
#guard readsBack (fun f => rootFlat f.2) ktreesSample
#guard readsBack (fun f => rootFlat f.2) unicodeFs

#guard ktreesMixedWatText (fun f => rootFlat f.2) ktreesSample ==
  "(type $t_0 (func (param i32 i32) (result i32)))\n" ++
  "(type $t_1 (func (param i64 i64) (result i64)))\n" ++
  "(func $f_0 (export \"f\") (type $t_0)\n" ++
  "  (param $x_0 i32) (param $x_1 i32) (result i32)\n" ++
  "  (local.get $x_0) (i32.const 7) call $f_1\n)\n" ++
  "(func $f_1 (export \"g\") (type $t_0)\n" ++
  "  (param $x_0 i32) (param $x_1 i32) (result i32)\n" ++
  "  (local.get $x_1) (i32.const -3) i32.rotl\n)\n" ++
  "(func $f_2 (export \"h\") (type $t_1)\n" ++
  "  (param $x_0 i64) (param $x_1 i64) (result i64)\n" ++
  "  (call $f_2 (local.get $x_0) (local.get $x_1)) (i64.const -1) i64.add\n)\n"

-- A folded call to `$f_1` under a flat `i32.add`, with only `$f_0` in scope: rejected.
#guard (CoreWat.textCore (ktreesMixedWatText (fun f => rootFlat f.2)
  [("f", ⟨.i32, .bin .add (.call 1 (.param 0) (.param 1)) (.param 1)⟩)])).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedTextTests

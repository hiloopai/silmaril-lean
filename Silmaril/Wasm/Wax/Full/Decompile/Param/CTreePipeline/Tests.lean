module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Binaryen.Exe.Encode
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
meta import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Executable regression tests: the production pipeline on constant-tree modules

These `#guard`s run in the interpreter. They are executable evidence on a small representative
suite, not proofs. In particular they discharge neither `Task.parseCTree` nor `Task.lowerCTree`.
For each sample tree:

* production `RoundTrip.sourcePrefix (treeMod t c.code)` is `ctreeAst t c` up to locations;
* production `RoundTrip.pipeline (treeMod t c.code)` returns a module with the same
  certified-encoder bytes as `treeMod t c.code`.

The suite covers both widths, parameters mixed with constants, the signed extrema and `-1`,
constant rotation receivers, and composed trees of depth 3. One guard checks that the byte
comparison rejects a different module. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipelineTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def lit (t : Silmaril.Wasm.IntType) (v : Int) : CTree t := .lit (BitVec.ofInt t.width v)

def x0 {t : Silmaril.Wasm.IntType} : CTree t := .param 0
def x1 {t : Silmaril.Wasm.IntType} : CTree t := .param 1

def suite32 : List (CTree .i32) :=
  [ lit .i32 0,
    lit .i32 (-2147483648),
    .bin .add x0 (lit .i32 (-5)),
    .bin .sub (lit .i32 2147483647) x1,
    .bin (.shr .signed) (lit .i32 (-1)) x0,
    .bin .rotl (lit .i32 5) x1,
    .bin .rotr (lit .i32 (-2147483648)) (lit .i32 (-1)),
    .bin .mul (.bin .sub x0 (lit .i32 (-2147483648))) (.bin (.div .unsigned) x1 (lit .i32 7)),
    .bin .xor (.bin .rotl (.bin .add x0 (lit .i32 (-5))) x1)
      (.bin (.rem .signed) (lit .i32 2147483647) (.bin .shl x1 (lit .i32 3))) ]

def suite64 : List (CTree .i64) :=
  [ lit .i64 3,
    lit .i64 (-9223372036854775808),
    .bin .add x0 (lit .i64 (-5)),
    .bin .and (lit .i64 9223372036854775807) x1,
    .bin .rotr (lit .i64 4294967296) x0,
    .bin .rotl (lit .i64 (-9223372036854775808)) (lit .i64 (-1)),
    .bin .or (.bin (.shr .unsigned) x1 (lit .i64 (-1))) (.bin .sub (lit .i64 0) x0),
    .bin .sub (.bin .rotl (.bin .mul x0 (lit .i64 (-9223372036854775808))) x1)
      (.bin (.div .signed) (lit .i64 9223372036854775807) (.bin .xor x1 (lit .i64 3))) ]

/-- Production decompile, render and parse give `ctreeAst t c` up to locations. -/
def sourceOk {t : Silmaril.Wasm.IntType} (c : CTree t) : Bool :=
  match RoundTrip.sourcePrefix (treeMod t c.code) with
  | .ok p => relocModule Loc.dummy p == relocModule Loc.dummy (ctreeAst t c)
  | .error _ => false

/-- The production pipeline on `m` returns a module with the bytes of `w`. -/
def pipelineGives (m w : Silmaril.Wasm.Module) : Bool :=
  match RoundTrip.pipeline m, Silmaril.Wasm.Binaryen.Exe.encodeModule? w with
  | .ok r, .ok bs => match Silmaril.Wasm.Binaryen.Exe.encodeModule? r with
    | .ok bs' => bs == bs'
    | .error _ => false
  | _, _ => false

def pipelineOk {t : Silmaril.Wasm.IntType} (c : CTree t) : Bool :=
  pipelineGives (treeMod t c.code) (treeMod t c.code)

#guard suite32.length == 9
#guard suite64.length == 8
#guard suite32.all sourceOk
#guard suite64.all sourceOk
#guard suite32.all pipelineOk
#guard suite64.all pipelineOk
-- The byte comparison distinguishes constants.
#guard !pipelineGives (treeMod .i32 (lit .i32 (-5)).code) (treeMod .i32 (lit .i32 5).code)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipelineTests

module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs

/-! # Executable regression tests: the native `.plain` text of the KTree sample

These `#guard`s run in the interpreter. They are executable evidence, not proofs. The production
printer `Wat.renderModule .plain` on `ktreesLowered ktreesSample` returns `ktreesWatText
ktreesSample`, and that text has the expected shape: two type fields, three functions with
their exports, named calls, a rotation and signed constants. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayoutTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

#guard Wat.renderModule .plain (ktreesLowered ktreesSample) == .ok (ktreesWatText ktreesSample)

#guard ktreesWatText ktreesSample ==
  "(type $t_0 (func (param i32 i32) (result i32)))\n" ++
  "(type $t_1 (func (param i64 i64) (result i64)))\n" ++
  "(func $f_0 (export \"f\") (type $t_0)\n" ++
  "  (param $x_0 i32) (param $x_1 i32) (result i32)\n" ++
  "  local.get $x_0\n  i32.const 7\n  call $f_1\n)\n" ++
  "(func $f_1 (export \"g\") (type $t_0)\n" ++
  "  (param $x_0 i32) (param $x_1 i32) (result i32)\n" ++
  "  local.get $x_1\n  i32.const -3\n  i32.rotl\n)\n" ++
  "(func $f_2 (export \"h\") (type $t_1)\n" ++
  "  (param $x_0 i64) (param $x_1 i64) (result i64)\n" ++
  "  local.get $x_0\n  local.get $x_1\n  call $f_2\n  i64.const -1\n  i64.add\n)\n"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayoutTests

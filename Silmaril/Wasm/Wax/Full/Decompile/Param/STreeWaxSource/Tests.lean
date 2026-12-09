module

import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxSourceTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

private def nested : STree :=
  .ite (.local 0) (.blk (.local 1)) (.bin .add (.local 0) (.blk (.local 1)))

example :
    Convert.decompile (treeMod .i32 (stCode nested)) =
      .ok (boundModuleAst .i32 [nested.wax]) :=
  decompile_stTree_bound nested

example (e : STree) :
    Convert.decompile (treeMod .i32 (stCode e)) = .ok (stAst e) :=
  decompile_stTree e

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxSourceTests

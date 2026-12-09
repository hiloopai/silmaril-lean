module

import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeSource.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeSource.Tests

open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat

private def e0 : STree :=
  .ite (.blk (.local 0)) (.ite (.local 1) (.local 0) (.local 1)) (.bin .add (.local 0) (.local 1))

example :
    (Source.module? (oneFuncWaxTree .i32 (stToks e0))).map Subtype.val =
      some (treeMod .i32 (stCode e0)) :=
  module_st e0

example :
    parseSupported? (oneFuncWaxTree .i32 (stToks e0)) = some (treeMod .i32 (stCode e0)) :=
  parseSupported_st e0

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeSource.Tests

module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.FoldTreeThms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile

example :
    (match Stack.moduleContext? singleI32Const, singleI32Const.funcs with
    | some C, [f] => Stack.foldFunc? C f = some [singleI32Const_foldTree]
    | _, _ => False) := singleI32Const_foldFunc_tree

example : Stack.foldModule? singleI32Const = some [[singleI32Const_foldTree]] :=
  singleI32Const_foldModule_tree

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

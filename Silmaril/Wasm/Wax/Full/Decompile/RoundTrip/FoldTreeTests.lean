module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.FoldTreeThms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile

example : Stack.foldModule? singleI32Const = some [[singleI32Const_foldTree]] :=
  singleI32Const_foldModule_tree

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

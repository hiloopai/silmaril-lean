module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

example : SingleI32Const singleI32Const := singleI32Const_inhabited
#guard pipelineExact

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

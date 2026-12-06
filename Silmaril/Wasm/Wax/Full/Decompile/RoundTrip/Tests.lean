module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

#guard SingleI32Const singleI32Const

#guard pipelineIsSingleI32Const

example : pipelineIsSingleI32Const = true := singleI32Const_pipeline_isExact

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

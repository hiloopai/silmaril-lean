module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

#guard SingleI32Const singleI32Const

example : pipeline singleI32Const = .ok singleI32Const := singleI32Const_pipeline

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ExceptBindTransportThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExceptBindTransportTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (n : UInt8) :
    (do let s ← encSection n 0 []; pure s) = .ok [] :=
  empty_section_bind n

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExceptBindTransportTests

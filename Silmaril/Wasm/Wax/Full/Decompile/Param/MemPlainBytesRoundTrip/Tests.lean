module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytesRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Statement checks and samples for the plain memory's byte round trip

* The headline statement at a symbolic memory type, and at the boundary memory types
  `i32 [65536, 65536]` and `i64 [0, 2^48]` with `mt.Valid` decided.
* Evaluated checks (`#guard`): from the encoder's bytes, production `decompileBytes`, render,
  `parseString` and `compileCore` return `memPlainMod mt` (by `Bridge.moduleEq`), and re-encoding
  returns the same bytes. These are evaluated, not proved; they sample the theorem. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytesRoundTripTests

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

example (mt : MemoryType) (hv : mt.Valid) :=
  bytes_roundTrip_memPlain mt hv

example := bytes_roundTrip_memPlain ⟨.i32, ⟨65536, some 65536⟩⟩ (by decide)
example := bytesClosed_encoded_memPlain ⟨.i64, ⟨0, some ⟨2 ^ 48, by decide⟩⟩⟩ (by decide)

/-- Decompile the encoder's bytes, render, parse and compile, then re-encode. -/
meta def cycle (mt : MemoryType) : Bool :=
  match encodeModule? (memPlainMod mt) with
  | .error _ => false
  | .ok bs =>
    match (do
        let d ← (Convert.decompileBytes ⟨bs.toArray⟩).mapError (fun _ => "decompile")
        let s ← (Render.render d).mapError (fun _ => "render")
        let p ← (parseString s).mapError (fun _ => "parse")
        RoundTrip.compileCore p : Except String Silmaril.Wasm.Module) with
    | .ok m => Bridge.moduleEq m (memPlainMod mt) && encodeModule? m == .ok bs
    | .error _ => false

#guard cycle ⟨.i32, ⟨1, some 2⟩⟩
#guard cycle ⟨.i64, ⟨0, some ⟨2 ^ 48, by decide⟩⟩⟩
#guard cycle ⟨.i32, ⟨65536, none⟩⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytesRoundTripTests

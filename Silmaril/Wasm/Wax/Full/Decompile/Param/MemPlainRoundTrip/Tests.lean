module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

/-! # Statement checks and samples for the plain memory round trip

* The headline statements at a symbolic memory type.
* Their instances at the boundary memory types `i32 [65536, 65536]`, `i64 [0, 2^48]` and
  `i32 [0]`, with `mt.Valid` decided.
* Evaluated checks (`#guard`):
  - production `RoundTrip.pipeline` returns `memPlainMod mt` on valid samples, compared by
    `Bridge.moduleEq` on every module field (`Bridge.moduleEq_iff`: it holds iff `=`);
  - production `Convert.decompile` rejects `memPlainMod mt` for invalid limits.

  These are evaluated, not proved; in particular the converse (rejection) is not a theorem. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainRoundTripTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

/-! ## Statement checks -/

example (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    Convert.decompile (memPlainMod mt) = .ok [memPlainTarget mt] :=
  decompile_memPlain mt hv

example (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    RoundTrip.pipeline (memPlainMod mt) = .ok (memPlainMod mt) :=
  pipeline_memPlain mt hv

example (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    RoundTrip.BytesClosed (memPlainMod mt) :=
  bytesClosed_memPlain mt hv

/-! ## Boundary instances -/

def i32Max : Silmaril.Wasm.MemoryType := ⟨.i32, ⟨65536, some 65536⟩⟩
def i64Max : Silmaril.Wasm.MemoryType := ⟨.i64, ⟨0, some ⟨2 ^ 48, by decide⟩⟩⟩
def i32Min : Silmaril.Wasm.MemoryType := ⟨.i32, ⟨0, none⟩⟩

example := pipeline_memPlain i32Max (by decide)
example := pipeline_memPlain i64Max (by decide)
example := pipeline_memPlain i32Min (by decide)
example := bytesClosed_memPlain i64Max (by decide)

/-! ## Evaluated checks -/

/-- Production `pipeline` returns `memPlainMod mt`, by `Bridge.moduleEq`. -/
meta def closes (mt : Silmaril.Wasm.MemoryType) : Bool :=
  match RoundTrip.pipeline (memPlainMod mt) with
  | .ok m => Bridge.moduleEq m (memPlainMod mt)
  | .error _ => false

#guard closes i32Max
#guard closes i64Max
#guard closes i32Min

/-- Whether production `Convert.decompile` accepts `memPlainMod mt`. -/
meta def decompiles (mt : Silmaril.Wasm.MemoryType) : Bool :=
  match Convert.decompile (memPlainMod mt) with
  | .ok _ => true
  | .error _ => false

#guard !decompiles ⟨.i32, ⟨65537, none⟩⟩
#guard !decompiles ⟨.i32, ⟨0, some 65537⟩⟩
#guard !decompiles ⟨.i64, ⟨⟨2 ^ 48 + 1, by decide⟩, none⟩⟩
#guard !decompiles ⟨.i32, ⟨5, some 4⟩⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainRoundTripTests

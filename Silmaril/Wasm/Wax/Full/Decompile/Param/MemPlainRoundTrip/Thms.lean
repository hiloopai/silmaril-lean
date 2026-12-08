module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
public import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemPlainRoundTrip

@[expose] public section

/-! # One plain defined memory: validation, decompile and the pipeline fixed point

For every Core memory type `mt` with `mt.Valid` (Core's `Mem_ok`), the module `memPlainMod mt`
(one defined memory, nothing else) is a fixed point of the production round trip:

* **Validation** (`validate_memPlain`): production `Validation.validate?` accepts it.
* **Decompile** (`decompile_memPlain`): production `Convert.decompile` returns exactly
  `[memPlainTarget mt]`. This includes the input validation it runs.
* **Pipeline** (`pipeline_memPlain`): production `RoundTrip.pipeline` (decompile, render,
  `parseString`, lower, resolve, Core projection) returns `memPlainMod mt`. It composes the
  decompile equation with `MemPlainLower.render_parse_compile_memPlain`.
* **Bytes** (`bytesClosed_memPlain`): `RoundTrip.bytesClosed_of_pipeline`. Every byte string the
  decoder accepts as `memPlainMod mt` goes through production decompile, render, parse and
  compile back to `memPlainMod mt`. Re-encoding the compiled module agrees with
  `encodeModule? (memPlainMod mt)`, and `canonical?` agrees with its `toOption`. As in
  `PipelineBytes.Defs`, these are agreements, not success claims: when the encoder fails on
  `memPlainMod mt`, both sides are the same error, and `canonical?` is `none`.

The only premise is `mt.Valid`. There is no fuel premise and no `Elab`/`Lower` dispatch cap.

**Not covered here.** Each stays open; none is claimed:
* **Encoder success:** that production `encodeModule? (memPlainMod mt)` returns some bytes. This
  needs facts about the LEB128 encoders on the limits and the section length.
* **A decoder-accepted byte string:** `BytesClosed (memPlainMod mt)` is proved, but no byte
  string `b` with `decodeModule b = .ok (memPlainMod mt)` is exhibited to instantiate it. So the
  positive byte round trip (`encode`, then `decode`, then the pipeline, then `encode` again) is
  not stated.
* The converse: that production rejects `memPlainMod mt` when `mt` is not valid. It is only
  evaluated in the tests.
* Exported or imported memories, data segments, memory instructions, shared memories and
  custom page sizes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

open Silmaril.Wasm.Wax.Full

/-- Production validation accepts `memPlainMod mt` for every valid memory type. -/
theorem validate_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    Silmaril.Wasm.Validation.validate? (memPlainMod mt) = some ⟨[], []⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainRoundTrip.validate_memPlain mt hv

/-- **The decompile equation**, input validation included. -/
theorem decompile_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    Convert.decompile (memPlainMod mt) = .ok [memPlainTarget mt] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainRoundTrip.decompile_memPlain mt hv

/-- **Representation round trip**: the production pipeline is the identity on the family. -/
theorem pipeline_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    RoundTrip.pipeline (memPlainMod mt) = .ok (memPlainMod mt) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainRoundTrip.pipeline_memPlain mt hv

/-- Every decoder-accepted encoding of `memPlainMod mt` closes. -/
theorem bytesClosed_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    RoundTrip.BytesClosed (memPlainMod mt) :=
  RoundTrip.bytesClosed_of_pipeline (pipeline_memPlain mt hv)

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

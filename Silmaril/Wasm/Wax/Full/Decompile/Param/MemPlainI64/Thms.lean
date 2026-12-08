module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
public import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemPlainI64

@[expose] public section

/-! # One i64 constant with arbitrary unused plain memories

The memories retain their order, widths and limits. Only memory validity is needed for the
Core fixed point. WAX text reads back up to locations; the compiler uses the actual parse.
The byte closure is stated separately for inputs accepted by the Core decoder. With the
wire-size bounds on the memory vector, the encoder succeeds and its bytes decode back. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64

open Silmaril.Wasm.Wax.Full

variable (ms : List Wasm.MemoryType) (b : BitVec 64)

theorem validate (hv : ∀ mt ∈ ms, mt.Valid) :
    Wasm.Validation.validate? (core ms b) = some ⟨[], []⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainI64.validate ms b hv

theorem decompile (hv : ∀ mt ∈ ms, mt.Valid) :
    Convert.decompile (core ms b) = .ok (ast ms b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainI64.decompile ms b hv

/-- Render and parse the generated WAX module, independently of Core memory validity. -/
theorem text : ∃ s p, Render.render (ast ms b) = .ok s ∧ parseString s = .ok p ∧
    relocModule Loc.dummy p = ast ms b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainI64.text ms b

/-- Compile the actual located module and recover the exact resolved payload and Core module. -/
theorem located (hv : ∀ mt ∈ ms, mt.Valid) (p : Module Loc) (hp : relocModule Loc.dummy p = ast ms b) :
    ∃ t o, Lower.lowerModule p = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      o.payload = payload ms b ∧ RoundTrip.compileCore p = .ok (core ms b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainI64.located ms b hv p hp

/-- The full source round trip, including Core compilation of the freshly parsed module. -/
theorem pipeline (hv : ∀ mt ∈ ms, mt.Valid) : RoundTrip.pipeline (core ms b) = .ok (core ms b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainI64.pipeline ms b hv

/-- Any decoder-accepted encoding compiles back to Core through WAX text. Re-encoding
agrees with the Core encoder, including when it fails. -/
theorem bytesClosed (hv : ∀ mt ∈ ms, mt.Valid) : RoundTrip.BytesClosed (core ms b) :=
  RoundTrip.bytesClosed_of_pipeline (pipeline ms b hv)

/-- Production Core encoding succeeds if the memory count and section body fit in `u32`. -/
theorem encode (hv : ∀ mt ∈ ms, mt.Valid) (hcount : ms.length < 2 ^ 32)
    (hsize : (memoryBody ms).length < 2 ^ 32) :
    ∃ bs, Wasm.Binaryen.Exe.encodeModule? (core ms b) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainI64.encode ms b hv hcount hsize

/-- The encoder's own output reads back as the original module. -/
theorem decode_of_encoded {bs : List UInt8}
    (he : Wasm.Binaryen.Exe.encodeModule? (core ms b) = .ok bs) :
    Wasm.Binary.Core.decode? ⟨bs.toArray⟩ = some (core ms b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainI64.decode_of_encoded ms b he

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeExportsDefs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemImportPipeline

/-! # A sole plain memory import through Wax source

Both names are arbitrary strings. `pipeline` closes `pipeline_of_parse` for memory32 and
memory64, with or without a maximum. The bytes results use the `wax-decompile` entry and
end at the same Core module, not at a comparison predicate or re-encoded bytes. -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly

open Silmaril.Wasm.Binaryen.Exe

variable (md nm : String) (mt : Wasm.MemoryType)

/-- Production decompile → render → parseString → compileCore, with exact Core equality. -/
theorem pipeline (hv : mt.Valid) :
    RoundTrip.pipeline (core md nm mt) = .ok (core md nm mt) := by
  obtain ⟨p, hs, hp⟩ := Proofs.Wasm.Wax.Full.Decompile.ParamMemImportPipeline.parse_text md nm mt
  exact pipeline_of_parse md nm mt hv hs hp

/-- Decode premise: the production reader returns this Core module. No writer premise. -/
theorem bytes_source_compile_of_decode (hv : mt.Valid) {b : ByteArray}
    (hd : Wasm.Binary.Core.Decode.decodeModule b = .ok (core md nm mt)) :
    ∃ p, Convert.decompileBytes b = .ok (ast md nm mt {}) ∧
      Render.render (ast md nm mt {}) = .ok (text md nm mt) ∧
      parseString (text md nm mt) = .ok p ∧ RoundTrip.compileCore p = .ok (core md nm mt) := by
  obtain ⟨p, hs, hp⟩ := Proofs.Wasm.Wax.Full.Decompile.ParamMemImportPipeline.parse_text md nm mt
  exact ⟨p, decompileBytes_of_decode md nm mt hv hd, render md nm mt {}, hs,
    compileCore_of_reloc md nm mt hv hp⟩

/-- The import payload fits a Wasm u32: count and kind take one byte each, and `nameBytes`
includes the UTF-8 length prefix. Writer success and decoding of its output are conclusions. -/
theorem encoded_bytes_source_compile (hv : mt.Valid)
    (hs : 2 + (nameBytes md).length + (nameBytes nm).length + (MemPlain.memBytes mt).length < 2 ^ 32) :
    ∃ bs p, encodeModule? (core md nm mt) = .ok bs ∧
      Wasm.Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (core md nm mt) ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ast md nm mt {}) ∧
      Render.render (ast md nm mt {}) = .ok (text md nm mt) ∧
      parseString (text md nm mt) = .ok p ∧ RoundTrip.compileCore p = .ok (core md nm mt) := by
  obtain ⟨bs, he, hd⟩ := Proofs.Wasm.Wax.Full.Decompile.ParamMemImportPipeline.encode_decode md nm mt hv hs
  obtain ⟨p, hp⟩ := bytes_source_compile_of_decode md nm mt hv hd
  exact ⟨bs, p, he, hd, hp⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly

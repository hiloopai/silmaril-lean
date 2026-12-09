module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemImportOnly

/-! # Exact Core read-back of a sole plain memory import

No name restriction: lowering decodes the original UTF-8 for both names. Core limits are
already bounded integers. `mt.Valid` requires min ≤ 2^(address width − 16) pages, and, if
max is present, min ≤ max ≤ the same bound. There are no other fields or memory exports.

`roundTrip` uses production decompilation and `compileCore` (lowering, resolution and Core
projection), not a comparison predicate. `pipeline_of_parse` additionally traverses text.
The remaining source obligation is parsing the rendered *attributed import*, not lowering
it: neither the bare memory cursor nor the attribute-free function/global import cursors
cover this field. No binary writer, byte equality or execution semantics are asserted. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly

variable (md nm : String) (mt : Wasm.MemoryType)

theorem validate (hv : mt.Valid) :
    Wasm.Validation.validate? (core md nm mt) = some ⟨[.mem mt], []⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemImportOnly.validate md nm mt hv

theorem decompile (hv : mt.Valid) : Convert.decompile (core md nm mt) = .ok (ast md nm mt {}) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemImportOnly.decompile md nm mt hv

theorem compileCore (s : Spans) (hv : mt.Valid) :
    RoundTrip.compileCore (ast md nm mt s) = .ok (core md nm mt) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemImportOnly.compileCore md nm mt s hv

theorem roundTrip (hv : mt.Valid) :
    ∃ d, Convert.decompile (core md nm mt) = .ok d ∧
      RoundTrip.compileCore d = .ok (core md nm mt) :=
  ⟨_, decompile md nm mt hv, compileCore md nm mt {} hv⟩

/-- Also covers the production bytes entry, without assuming a particular writer or layout. -/
theorem decompileBytes_of_decode (hv : mt.Valid) {b : ByteArray}
    (hd : Wasm.Binary.Core.Decode.decodeModule b = .ok (core md nm mt)) :
    Convert.decompileBytes b = .ok (ast md nm mt {}) :=
  decompileBytes_of_decode_decompile hd (decompile md nm mt hv)

theorem decompileBytes_of_encodes (hv : mt.Valid) {b : ByteArray}
    (he : Wasm.Binary.Core.Encodes b.data.toList (core md nm mt)) :
    Convert.decompileBytes b = .ok (ast md nm mt {}) :=
  decompileBytes_of_encodes_decompile (decompile md nm mt hv)
    (by simp [Wasm.Binary.Core.WithinLocalsLimit, core]) he

theorem render (s : Spans) : Render.render (ast md nm mt s) = .ok (text md nm mt) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemImportOnly.render md nm mt s

theorem compileCore_of_reloc (hv : mt.Valid) {p : Module Loc}
    (hp : relocModule Loc.dummy p = ast md nm mt {}) :
    RoundTrip.compileCore p = .ok (core md nm mt) := by
  obtain ⟨s, rfl⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.MemImportOnly.ast_of_reloc md nm mt hp
  exact compileCore md nm mt s hv

theorem pipeline_of_parse (hv : mt.Valid) {p : Module Loc}
    (hs : parseString (text md nm mt) = .ok p) (hp : relocModule Loc.dummy p = ast md nm mt {}) :
    RoundTrip.pipeline (core md nm mt) = .ok (core md nm mt) := by
  simp [RoundTrip.pipeline, RoundTrip.sourcePrefix, decompile md nm mt hv, render, hs,
    compileCore_of_reloc md nm mt hv hp, Except.mapError, bind, Except.bind]

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly

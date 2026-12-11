module

public import Silmaril.Machine.Ghidra.Varint.Codec.Fixture
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateCodec

/-! # Cached per-instruction kernel check for `Codec.code` `G → V → G` round-trip -/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.VexGhidra

/-- Per-instruction `G → V → G` check on a single raw `Codec.Instr`:
both `ghidraCodecInstrToVex` and `vexBlockToGhidraCodecPacket` succeed,
preserving entry PC, single-instruction `[⟨i.pc, i.size⟩]` mark span,
`retMark? = none`, and single-instruction PC projection `[i.pc]`. -/
@[expose] def gvgOneCodecOk (i : Codec.Instr) : Bool :=
  match ghidraCodecInstrToVex i with
  | .error _ => false
  | .ok b =>
    b.address == i.pc &&
    match vexBlockToGhidraCodecPacket b with
    | .error _ => false
    | .ok p =>
      p.entry == i.pc &&
      p.bodyMarks == [⟨i.pc, i.size⟩] &&
      p.retMark? == none &&
      p.instrs.map (·.pc) == [i.pc]

set_option maxRecDepth 200000 in
theorem codec_code_all_gvgOneOk : Codec.code.all gvgOneCodecOk = true := by
  decide +kernel

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections

/-- Each field has its own spelling, lexer segment and parser cursor. The segment
includes the proof that its internal budget fits production's token allowance. -/
def Readable (d : Module Loc) : Prop :=
  ∀ f ∈ d, ∃ seg : Param.FieldSeqParse.FieldSeg, ∃ text,
    seg.target = f ∧ Param.FieldRoundTrip.FieldRT seg text

end Silmaril.Wasm.Wax.Full.Decompile.Sections

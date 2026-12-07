module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Defs

/-! # The negated `f32` ascription node

`f32NegCastAt s li hi lop lo hl lc hc` is `(-s : f32)`, the shape `Convert.floatLit .f32 b` has
for a negative `b`, with explicit locations and hints: the unsigned float literal `s` at
`li`/`hi`, its `neg` (operator at `lop`) at `lo`/`hl`, and the ascription at `lc`/`hc`. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- `-s`: the negation at `lo`/`hl` (operator at `lop`) of the literal at `li`/`hi`. -/
def negFloatAt (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) : Instr Loc :=
  .mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) li hi)) lo hl

/-- `(-s : f32)`. -/
def f32NegCastAt (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) (lc : Loc)
    (hc : Hints) : Instr Loc :=
  .mk (.cast (negFloatAt s li hi lop lo hl) (.ascribed .f32)) lc hc

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch

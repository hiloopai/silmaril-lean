module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs

/-! # The direct `f32` ascription node

`f32CastAt s lo hl lc hc` is the ascription `(s : f32)` of the unsigned float literal `s`. The
literal sits at `lo` with hints `hl`, and the cast at `lc` with hints `hc`. The negated spelling
`(-s : f32)` is not covered.

`f32CastStore` is the store after the cast is elaborated from the one-root entry store
`floatElabSetupState.store`: the return root and the literal and cast cells, all settled to
`f32`. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- `(s : f32)`: the literal at `lo`/`hl` under the ascription at `lc`/`hc`. -/
def f32CastAt (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints) : Instr Loc :=
  .mk (.cast (.mk (.float s) lo hl) (.ascribed .f32)) lc hc

/-- Three roots settled to `f32`: the entry root, the literal cell `1` and the cast cell `2`. -/
def f32CastStore : Store :=
  { nodes := #[.root (.valtype ⟨.f32, none⟩), .root (.valtype ⟨.f32, none⟩),
    .root (.valtype ⟨.f32, none⟩)] }

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

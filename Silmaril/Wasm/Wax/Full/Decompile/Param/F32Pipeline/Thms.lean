module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32Pipeline

/-! # The production `f32` constant round trip, for every bit pattern

**The located seam.** On main, the parser side gives the source prefix only up to locations:
`F32ModuleParse.sourcePrefix_constF32_sameUpToLoc`, which builds on the unconditional
`exprF32Lit`. The lowering side is stated at explicit locations with literally empty hints:
`F32ModuleLower.compileCore_constF32AstAt` (#9388). These results connect the two.

* `isEmpty_iff_eq_empty`: `Lower.Hints.isEmpty h = true` is a Boolean test on the three
  optional fields of `Hints` (`branch`, `freq`, `targets`). It holds exactly when `h` is literally
  `{}`. #9384's inversions conclude `isEmpty`, while the template `constF32AstAt` carries `{}`.
  This lemma, and `ConstReloc.hints_inv` (`relocHints l h = {} → h = {}`), turn the one into the
  other explicitly.
* `f32LitAt_of_reloc`: a body instruction that relocates to the dummy-located `f32LitAt b` is
  `f32LitAt b lo lop li lc` at some locations, with every hint `{}`. It uses #9384's
  `reloc_f32CastAt_inv` and `reloc_f32NegCastAt_inv` for the cast and negation hints. The inner
  literal's hint, which those lemmas leave unconstrained, comes from `ConstReloc.hints_inv`.
* `constF32AstAt_of_reloc`, `constF32AstAt_of_sameUpToLoc`: the same for the whole module shell,
  as in `ParseI64`.
* `sourcePrefix_constF32_located`: production `RoundTrip.sourcePrefix (constF32 b)`, i.e.
  decompile, render and parse, returns exactly `constF32AstAt b ls lc` for some locations.

**The round trip.**

* `pipeline_constF32`: production `RoundTrip.pipeline (constF32 b) = .ok (constF32 b)` for every
  `b : BitVec 32`, with **no premise**. The pipeline is decompile, render, parse, lower, resolve
  and project, and the parsed module keeps its real source locations.

Byte encoding/decoding and `f64` are not covered.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32Pipeline

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

theorem isEmpty_iff_eq_empty (h : Hints) : Lower.Hints.isEmpty h = true ↔ h = {} :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Pipeline.isEmpty_iff_eq_empty h

theorem f32LitAt_of_reloc (b : BitVec 32) {i : Instr Loc}
    (H : relocInstr Loc.dummy i = F32BodyElab.f32LitAt b Loc.dummy Loc.dummy Loc.dummy Loc.dummy) :
    ∃ lo lop li lc, i = F32BodyElab.f32LitAt b lo lop li lc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Pipeline.f32LitAt_of_reloc b H

theorem constF32AstAt_of_reloc (b : BitVec 32) {p : Module Loc}
    (H : relocModule Loc.dummy p = constF32AstAt b .dummy Loc.dummy) :
    ∃ ls lc, p = constF32AstAt b ls lc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Pipeline.constF32AstAt_of_reloc b H

theorem constF32AstAt_of_sameUpToLoc (b : BitVec 32) {p : Module Loc}
    (h : SameUpToLoc p (constModuleAst .f32 (Convert.floatLit .f32 b))) :
    ∃ ls lc, p = constF32AstAt b ls lc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Pipeline.constF32AstAt_of_sameUpToLoc b h

theorem sourcePrefix_constF32_located (b : BitVec 32) :
    ∃ ls lc, RoundTrip.sourcePrefix (constF32 b) = .ok (constF32AstAt b ls lc) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Pipeline.sourcePrefix_constF32_located b

/-- **The production `f32` constant round trip**, for every `b`, with no premise. -/
theorem pipeline_constF32 (b : BitVec 32) :
    RoundTrip.pipeline (constF32 b) = .ok (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Pipeline.pipeline_constF32 b

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32Pipeline

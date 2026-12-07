module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatSignedLocated

/-! # The parsed signed float literal, at its source locations

`FloatParse.expr_float_signed` reads the signed float window `±mag` (followed by any stop token)
only up to locations: `relocInstr Loc.dummy e = signedFloat neg mag`. This topic recovers the
parsed node exactly, as `signedFloatAt neg mag lo lop li`. The empty hints are proved from the
parse, not assumed.

* `hints_of_reloc`: relocation keeps each hint field's `none`/`some` shape, so
  `relocHints Loc.dummy h = {}` gives `h = {}`.
* `reloc_signedFloat_inv`: a node relocating to `signedFloat neg mag` is
  `signedFloatAt neg mag lo lop li` for some locations. In the positive case the witness picks
  `Loc.dummy` for the unused `lop` and `li`.
* `expr_float_signed_located`: production `expr ts (n + 4) 0 false` returns exactly
  `signedFloatAt neg mag lo lop li` for some source locations and consumes the window. The
  premises are `expr_float_signed`'s: the window, then a token `u` with `Stops 0 u`.
* `reloc_floatLit_f64_inv`: the `f64` instance. A node relocating to the decompiler's
  `Convert.floatLit .f64 b` is `signedFloatAt (floatNeg 11 52 b) (floatMag 11 52 b) lo lop li`.

**Scope.** Expression level only. No module shell, elaboration or lowering claim, and no `f32`
ascription (that is `F32ParseLit`). No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL Silmaril.Wasm.Wax.Full.LexInt

/-- Relocation keeps hints' shape: a node relocating to empty hints has empty hints. -/
theorem hints_of_reloc {h : Hints} (hh : relocHints Loc.dummy h = {}) : h = {} :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.hints_of_reloc hh

/-- At `Loc.dummy`, the located signed float is `signedFloat`. -/
theorem signedFloatAt_dummy (neg : Bool) (mag : String) :
    signedFloatAt neg mag Loc.dummy Loc.dummy Loc.dummy = signedFloat neg mag :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.signedFloatAt_dummy neg mag

/-- A node relocating to `signedFloat neg mag` is `signedFloatAt neg mag` at some locations. -/
theorem reloc_signedFloat_inv {e : Instr Loc} {neg : Bool} {mag : String}
    (h : relocInstr Loc.dummy e = signedFloat neg mag) :
    ∃ lo lop li, e = signedFloatAt neg mag lo lop li :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.reloc_signedFloat_inv h

/-- **The parsed signed float is `signedFloatAt`**, at its source locations, with empty hints. -/
theorem expr_float_signed_located {ts : Array LToken} {i n : Nat} {neg : Bool} {mag : String}
    {u : Token} {r : List Token} (h : (KL ts).drop i = floatSignedKinds neg mag ++ u :: r)
    (hu : Stops 0 u) :
    ∃ lo lop li, frun (expr ts (n + 4) 0 false) i =
      .ok ((signedFloatAt neg mag lo lop li, .plain), i + (floatSignedKinds neg mag).length) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.expr_float_signed_located h hu

/-- The `f64` instance: a node relocating to the decompiled `f64` literal is located. -/
theorem reloc_floatLit_f64_inv {e : Instr Loc} {b : BitVec 64}
    (h : relocInstr Loc.dummy e = Convert.floatLit .f64 b) :
    ∃ lo lop li, e = signedFloatAt (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) lo lop li :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.reloc_floatLit_f64_inv h

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs

/-! # The located `f32` literal body and its production elaboration output

* `f32LitAt b lo lop li lc`: `Convert.floatLit .f32 b` with explicit locations and empty hints.
  For a clear sign bit it is `(mag : f32)` with the literal at `lo`. For a set sign bit it is
  `(-mag : f32)` with the literal at `li` and the `neg` (operator at `lop`) at `lo`. The
  ascription is at `lc`. `mag` is `floatMag 8 23 b.toNat`.
* `constF32ElabTyped b lo lop li lc`: the typed body. The literal, and the negation when
  present, are on cell `1`, and the ascription on cell `2`. Every hint is empty.

The final store is `F32CastDispatch.f32CastStore`: three roots holding `f32`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `Convert.floatLit .f32 b` with explicit locations. -/
def f32LitAt (b : BitVec 32) (lo lop li lc : Loc) : Instr Loc :=
  if floatNeg 8 23 b.toNat then
    F32NegCastDispatch.f32NegCastAt (floatMag 8 23 b.toNat) li {} lop lo {} lc {}
  else F32CastDispatch.f32CastAt (floatMag 8 23 b.toNat) lo {} lc {}

/-- The typed body production elaboration returns. -/
def constF32ElabTyped (b : BitVec 32) (lo lop li lc : Loc) : TypedInstr :=
  if floatNeg 8 23 b.toNat then
    .mk (.cast (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float (floatMag 8 23 b.toNat)) ⟨#[1], li⟩ {}))
      ⟨#[1], lo⟩ {}) (.ascribed .f32)) ⟨#[2], lc⟩ {}
  else .mk (.cast (.mk (.float (floatMag 8 23 b.toNat)) ⟨#[1], lo⟩ {}) (.ascribed .f32))
    ⟨#[2], lc⟩ {}

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32BodyElab

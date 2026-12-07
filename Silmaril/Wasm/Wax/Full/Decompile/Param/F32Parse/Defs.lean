module

public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar

@[expose] public section

/-! # The open `f32` ascribed-literal obligation

The decompiled `f32` literal is `(±mag : f32)`. `Task.exprF32Lit b` states the step this lane
leaves open: production `expr` reads that window as `Convert.floatLit .f32 b`, up to locations.
The parse runs through `operand`'s parenthesized ascription branch, and the inner expression stops
at `:`. Those cursor steps are shared with the `i64` ascribed literal and are proved separately.
`F32Parse.Thms` reduces the whole `f32` module read-back to this obligation. It is not proved
here; it is proved for every `b` by `F32ModuleParse.exprF32Lit` (#8770).

The drop-window parser model (`KL`, `frun`) comes from the fragment lane's `ParseGrammar`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **The `f32` ascribed-literal obligation** (discharged by `F32ModuleParse.exprF32Lit`). In every token array `ts`, wherever the
`f32` literal window `(±mag : f32)` is followed by `;`, production `expr ts (n + 8) 0 false`
consumes exactly that window, for every `n`, and returns `Convert.floatLit .f32 b` up to
locations. The fuel `n + 8` leaves room for the nested parse: `operand`, the parenthesized
inner expression, and the unary minus with its operand. It needs the shared colon-stop and outer
ascription cursor steps. -/
def Task.exprF32Lit (b : BitVec 32) : Prop :=
  ∀ (ts : Array LToken) n i r,
    (KL ts).drop i = f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++ .semi :: r →
    ∃ e, frun (Parse.expr ts (n + 8) 0 false) i = .ok ((e, .plain), i +
        (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)).length) ∧
      relocInstr Loc.dummy e = Convert.floatLit .f32 b

end Silmaril.Wasm.Wax.Full.Decompile.Param

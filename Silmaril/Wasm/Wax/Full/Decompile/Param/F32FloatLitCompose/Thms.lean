module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32FloatLitCompose

/-! # The decompiler's actual `f32` literal, elaborated and lowered

`Convert.floatLit .f32 b` is the node the decompiler emits for an `f32` constant with bits `b`.
Its locations are `Loc.dummy` and its hints are empty.

* `floatLit_f32_pos`, `floatLit_f32_neg`: by the sign bit `floatNeg 8 23 b.toNat`, the node is
  exactly `f32CastAt (floatMag 8 23 b.toNat) …` (#9363) or `f32NegCastAt (floatMag 8 23 b.toNat) …`
  (#9372).
* `elabWith_lowerWith_floatLit_f32`: for every `b : BitVec 32`, from the one-root `[f32]` entry
  store, production `elabWith (configWith refs false)` elaborates the node, and the result store
  is `f32CastStore`. Production `Lower.lowerWith`, under that store's typing, then emits exactly
  `[.const (.f32 (signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)))]`, i.e. the
  emitted sign followed by the magnitude text, as a single constant. This holds for any lanes,
  `TypeInfo` and lowering state, and the state is unchanged.

**Exact text, not bits.** This equates the emitted constant's *spelling* with the decompiler's
sign and magnitude text. It does not claim that the spelling reads back as `b` through a WAT or
float decoder, or anything about value semantics. Other entry stores, function- and module-level
composition, and parsing are not covered.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch

theorem floatLit_f32_pos (b : BitVec 32) (h : floatNeg 8 23 b.toNat = false) :
    Decompile.Convert.floatLit .f32 b =
      f32CastAt (floatMag 8 23 b.toNat) Loc.dummy {} Loc.dummy {} :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose.floatLit_f32_pos b h

theorem floatLit_f32_neg (b : BitVec 32) (h : floatNeg 8 23 b.toNat = true) :
    Decompile.Convert.floatLit .f32 b =
      f32NegCastAt (floatMag 8 23 b.toNat) Loc.dummy {} Loc.dummy Loc.dummy {} Loc.dummy {} :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose.floatLit_f32_neg b h

theorem elabWith_lowerWith_floatLit_f32 (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (b : BitVec 32)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ∃ j st', ((elabWith (configWith refs false) (Decompile.Convert.floatLit .f32 b)).run env).run
          st = .ok (j, st') ∧ st'.store = f32CastStore ∧
      ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
        .ok ([.const (.f32 (signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)))], lst) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose.elabWith_lowerWith_floatLit_f32
    refs lanes env st info lst b hs

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32FloatLitCompose

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Literal.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32ClassifierFinite

/-! # The f32 literal classifier on every unsigned magnitude the decompiler prints

For `b : BitVec 32`, write `E = b.toNat / 2^23 % 2^8` for the exponent field,
`M = b.toNat % 2^23` for the mantissa, and `k = E - 127`. `floatMag 8 23 b.toNat` is the
unsigned magnitude. The sign bit is not part of it.

* `floatMag_f32_normal` (`0 < E < 255`): the magnitude is
  `"0x1." ++ hexDigits 6 (2M) ++ "p" ++ repr k` when `k < 0`, and with `"p+"` otherwise.
* `floatMag_f32_subnormal` (`E = 0`, `M ≠ 0`): it is `"0x0." ++ hexDigits 6 (2M) ++ "p-126"`.
* `floatType_f32_normal`, `floatType_f32_subnormal`: in both classes the production
  `Literal.finiteParts` reads the exact value, and `Literal.isFloat32` accepts it, so
  `Literal.floatType` gives `.float`.
* `floatType_f32`: with the zero, `inf` and NaN-payload classes (`F32Classifier`, #9365), this
  holds for **every** `b : BitVec 32`.
* `elabWith_lowerWith_f32Cast_bits`: the cast `(floatMag 8 23 b.toNat : f32)` elaborates, and its
  output lowers to `[.const (.f32 (floatMag 8 23 b.toNat))]`, with no classifier premise. It is
  `F32CastLower.elabWith_lowerWith_f32Cast` (#9367) with `floatType_f32`. The one-root `[f32]`
  entry store and empty hints are still premises.
* `digits_toDigits`: reusable. `Literal.digits b` reads back `Nat.toDigits b n` as `n` for
  `1 < b ≤ 16`.

**Not covered:** the signed literal. A negative `b` is spelled `-mag` by the decompiler, and its
`neg` elaboration is not covered here. Also not covered: what `f32` value the printed spelling
denotes, which is not proved equal to `b`, and parsing.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile.Param

theorem digits_toDigits {b : Nat} (hb : 1 < b) (hb16 : b ≤ 16) (n : Nat) :
    Literal.digits b (Nat.toDigits b n) = some n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.digits_toDigits hb hb16 n

theorem floatMag_f32_normal (b : BitVec 32) (he0 : 0 < b.toNat / 2 ^ 23 % 2 ^ 8)
    (he1 : b.toNat / 2 ^ 23 % 2 ^ 8 < 255) :
    floatMag 8 23 b.toNat = "0x1." ++ Decompile.Convert.hexDigits 6 (b.toNat % 2 ^ 23 * 2) ++
      (let k : Int := ((b.toNat / 2 ^ 23 % 2 ^ 8 : Nat) : Int) - 127
       if k < 0 then "p" ++ k.repr else "p+" ++ k.repr) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.floatMag_f32_normal b he0 he1

theorem floatMag_f32_subnormal (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 0)
    (hm : b.toNat % 2 ^ 23 ≠ 0) :
    floatMag 8 23 b.toNat = "0x0." ++ Decompile.Convert.hexDigits 6 (b.toNat % 2 ^ 23 * 2) ++
      ("p" ++ (-126 : Int).repr) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.floatMag_f32_subnormal b he hm

theorem floatType_f32_normal (b : BitVec 32) (he0 : 0 < b.toNat / 2 ^ 23 % 2 ^ 8)
    (he1 : b.toNat / 2 ^ 23 % 2 ^ 8 < 255) :
    Literal.floatType (floatMag 8 23 b.toNat) = .float :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.floatType_f32_normal b he0 he1

theorem floatType_f32_subnormal (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 0)
    (hm : b.toNat % 2 ^ 23 ≠ 0) :
    Literal.floatType (floatMag 8 23 b.toNat) = .float :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.floatType_f32_subnormal b he hm

theorem floatType_f32 (b : BitVec 32) : Literal.floatType (floatMag 8 23 b.toNat) = .float :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.floatType_f32 b

theorem elabWith_lowerWith_f32Cast_bits (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (b : BitVec 32) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] })
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true) :
    ∃ j st', ((elabWith (configWith refs false)
        (F32CastDispatch.f32CastAt (floatMag 8 23 b.toNat) lo hl lc hc)).run env).run st =
        .ok (j, st') ∧
      ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
        .ok ([.const (.f32 (floatMag 8 23 b.toNat))], lst) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.elabWith_lowerWith_f32Cast_bits
    refs lanes env st info lst b lo hl lc hc hs hhl hhc

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite

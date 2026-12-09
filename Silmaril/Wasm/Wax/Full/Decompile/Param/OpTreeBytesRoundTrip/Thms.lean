module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytesFixpoint.Thms

/-! # Rotation-free operator trees: the byte round trips without the lowering premise

The operator-tree byte chains on `main` take the lowering premise `Task.lowerTree t e`:

* `decompileBytes_compileWat_readback_of_lowerTree` and `roundTrip_of_lowerTree`
  (`OpTreeWaxRoundTrip`) cover bytes → Wax → WAT → Core;
* `pwMod_bytes_fixpoint_nil_of` (`PwBytesFixpoint`) covers the exact-bytes fixpoint on
  `pwMod t [] e` (the parameter-write module with no writes), from the encoder's bytes through Wax
  source and `compileCore` back to the same bytes.

`BoundLowerAt.lowerTree_of` (#9217) discharges that premise for every rotation-free tree of depth
at most `99999`. This file only composes the two; it proves nothing new about any stage.

**Boundary.** The bounds are those of `lowerTree_of`, plus the encoder bound for the fixpoint:

* `e.NoRot`: trees with `rotl`/`rotr` are excluded (the constant-tree lane covers rotations).
* `e.depth ≤ 99999`: production elaboration and lowering stop at fuel `100000`.
* `instrBound e + 8 < 2 ^ 32`, for the fixpoint only: the encoder's size bound.

Wax's WAT is identifier-form text read by the source elaborator. This is text read-back, not
validation, and it makes no claim about any byte output of `compileWat`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Bytes → Wax → WAT → Core** for every rotation-free operator tree within the production
fuel: any bytes encoding the module decompile, render, compile to WAT and read back as it. -/
theorem decompileBytes_compileWat_readback {t : Silmaril.Wasm.IntType} {e : OpTree}
    {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (treeMod t (e.code t)))
    (hr : e.NoRot) (hd : e.depth ≤ 99999) :
    ∃ a s, Convert.decompileBytes bytes = .ok a ∧ Render.render a = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (waxText t e) ∧
      CoreWat.textCore (waxText t e) = some (treeMod t (e.code t)) :=
  decompileBytes_compileWat_readback_of_lowerTree he (lowerTree_of t e hr hd)

/-- **The WAT round trip is the identity** on rotation-free operator-tree modules within the
production fuel. -/
theorem roundTrip_treeMod (t : Silmaril.Wasm.IntType) (e : OpTree) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) :
    ((Convert.decompile (treeMod t (e.code t))).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (treeMod t (e.code t)) :=
  roundTrip_of_lowerTree t e (lowerTree_of t e hr hd)

/-- **The exact-bytes fixpoint** for every rotation-free operator tree within the production fuel
and the encoder bound: the encoder's bytes decompile, render, parse and compile back to the module,
whose encoding is the same bytes. -/
theorem pwMod_bytes_fixpoint_nil (t : Silmaril.Wasm.IntType) (e : OpTree) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t [] e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t [] e)]) ∧
      Render.render (xtreesAstL [("run", pwFn t [] e)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (pwMod t [] e) ∧
      Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod t [] e) = .ok bs :=
  pwMod_bytes_fixpoint_nil_of t e (lowerTree_of t e hr hd) hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param

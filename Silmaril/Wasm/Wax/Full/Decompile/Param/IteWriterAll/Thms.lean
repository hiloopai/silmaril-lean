module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteLowerAt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteWriterAll

/-! # The single-`if` production compile and byte round trip, rotations included

The writer theorems of `Param.OneFuncWriter` (#9563) take `hr : iNoRot c a b = true` only to call
I4's `lowerIT_of`. This module re-composes the same writer facts with `lowerIT_of_all`
(`IteLowerAt`), which proves the lowering premise for **every** tree triple. So the theorems below
hold for conditions and arms that contain rotations.

Each keeps two premises:
* the **real size bound** `hsz` on the framed code section, the same as in the writer theorems;
* the **remaining fuel bound** `hd : iDepth c a b + 2 ≤ Lower.dispatchFuel`. It is a bound on
  production's elaboration and lowering dispatch fuel (`100000`), not a property of the program.
  It will be dropped once the production dispatch-fuel work lands.

The writer files are reused read-only. Their internal step `compile_of_parse` is restated in the
proof module. Nothing here is a semantic claim. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteWriterAll

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

/-- Production `toOutput`, the writer and decoding on every located module of `iAst c a b`,
rotations included. `hd` is the remaining **fuel bound**. -/
theorem toOutput_writer_ite_all {c a b : BTree} (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    {p : Module Loc} (hp : SameUpToLoc p (iAst c a b))
    (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Pipeline.toOutput {} p = .ok (itOutput c a b) ∧
      Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWriterAll.toOutput_writer_ite_all hd hp hsz

/-- Production `Pipeline.compile` after any parse located-equal to `iAst c a b`, rotations
included. `hd` is the remaining **fuel bound**. -/
theorem compile_ite_of_parse_all {c a b : BTree} (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    {src : ByteArray} {p : Module Loc} (hp : parseBytes src = .ok p)
    (hs : SameUpToLoc p (iAst c a b)) (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) :
    Pipeline.compile {} src = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWriterAll.compile_ite_of_parse_all hd hp hs hsz

/-- Production `Pipeline.compile` on the rendered text `iModText c a b`, rotations included.
`hd` is the remaining **fuel bound**. -/
theorem compile_iModText_all {c a b : BTree} (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) :
    Pipeline.compile {} (iModText c a b).toUTF8 = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWriterAll.compile_iModText_all hd hsz

/-- **The decoded-byte round trip, rotations included.** Any bytes encoding `iMod c a b`
decompile to `iAst c a b`, which renders to `str`. Production `compile` maps `str` to bytes that
decode to the same Core module as the input. `hd` is the remaining **fuel bound**. -/
theorem compile_roundTrip_ite_all {c a b : BTree} (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) {bytes₀ : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes₀.data.toList (iMod c a b)) :
    ∃ str, Convert.decompileBytes bytes₀ = .ok (iAst c a b) ∧ Render.render (iAst c a b) = .ok str ∧
      Pipeline.compile {} str.toUTF8 = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes₀ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWriterAll.compile_roundTrip_ite_all hd hsz he

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteWriterAll

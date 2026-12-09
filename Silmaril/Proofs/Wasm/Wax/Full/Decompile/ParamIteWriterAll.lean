module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteCompileWat.Thms
public import Silmaril.Wasm.Binary.Core.Readback.Thms

@[expose] public section

/-! # Proofs: the single-`if` writer composition without `iNoRot`

These are the writer theorems of `OneFuncWriter` (#9563, 3be6cac4) re-composed with I4's
`lowerIT_of_all` in place of `lowerIT_of`. The writer files are reused read-only. The one step
that is internal to them, `compile_of_parse` (production `Pipeline.compile` after a parse with no
open conditions), is restated here from production definitions. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteWriterAll

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

theorem compile_of_parse {src : ByteArray} {p : Module Loc} (hp : parseBytes src = .ok p)
    (hc : Pipeline.openConds p = []) :
    Pipeline.compile {} src =
      (Pipeline.toOutput {} p >>= fun out => (Binary.outputBytes out).mapError .encode) := by
  unfold Pipeline.compile
  simp only [frontEnd, hp, specialize, Except.mapError, bind, Except.bind, hc,
    List.isEmpty_nil, ↓reduceIte]

theorem toOutput_writer_ite_all {c a b : BTree} (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    {p : Module Loc} (hp : SameUpToLoc p (iAst c a b))
    (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Pipeline.toOutput {} p = .ok (itOutput c a b) ∧
      Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  toOutput_writer_of {} (lowerIT_of_all c a b hd p hp) hsz

theorem compile_ite_of_parse_all {c a b : BTree} (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    {src : ByteArray} {p : Module Loc} (hp : parseBytes src = .ok p)
    (hs : SameUpToLoc p (iAst c a b)) (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) :
    Pipeline.compile {} src = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) := by
  obtain ⟨ht, hw, hD, hdc⟩ := toOutput_writer_ite_all hd hs (codeContent_length_lt hsz)
  refine ⟨?_, hD, hdc⟩
  rw [compile_of_parse hp (openConds_ite hs), ht]
  simp [bind, Except.bind, hw, Except.mapError]

theorem compile_iModText_all {c a b : BTree} (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) :
    Pipeline.compile {} (iModText c a b).toUTF8 = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) := by
  obtain ⟨p, hp, -, hs⟩ := parse_iModText c a b
  exact compile_ite_of_parse_all hd hp hs hsz

theorem compile_roundTrip_ite_all {c a b : BTree} (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) {bytes₀ : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes₀.data.toList (iMod c a b)) :
    ∃ str, Convert.decompileBytes bytes₀ = .ok (iAst c a b) ∧ Render.render (iAst c a b) = .ok str ∧
      Pipeline.compile {} str.toUTF8 = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes₀ := by
  obtain ⟨str, p, -, hR, hp, -, hs⟩ := sourcePrefix_ite c a b
  obtain ⟨hC, hD, -⟩ := compile_ite_of_parse_all hd hp hs hsz
  refine ⟨str, decompileBytes_iMod_of_encodes he, hR, hC, ?_⟩
  rw [hD, Silmaril.Wasm.Binary.Core.Decode.decodeModule_complete he (iMod_withinLocalsLimit c a b)]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteWriterAll

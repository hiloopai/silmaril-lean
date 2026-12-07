module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatLeafParse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatParse

@[expose] public section

/-! # Proofs: float method receivers

`frun_operand_frecv`: production `operand` reads the receiver `fleafKinds t Render.pPostfix b`
before any token. `f32` and negative `f64` receivers are parenthesized, so this is
`FloatLeafParse.operand_fleafKinds`. A nonnegative `f64` receiver is one float token, read by
`FloatParse.frun_operand_float`, which looks at no follower.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatRecvParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem frun_operand_frecv (t : Silmaril.Wasm.FloatType) (b : BitVec t.width)
    {ts : Array LToken} {i n : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = fleafKinds t Render.pPostfix b ++ u :: r) :
    ∃ x, frun (operand ts (n + 6)) i =
        .ok ((x, .plain), i + (fleafKinds t Render.pPostfix b).length) ∧
      relocInstr Loc.dummy x = floatWax t b := by
  cases t with
  | f32 =>
    exact FloatLeafParse.operand_fleafKinds .f32 Render.pPostfix b h (fun hp => by
      simp [fleafParen] at hp)
  | f64 =>
    cases hp : fleafParen .f64 Render.pPostfix b with
    | true =>
      exact FloatLeafParse.operand_fleafKinds .f64 Render.pPostfix b h (fun hp' => by
        rw [hp] at hp'; cases hp')
    | false =>
      have hneg : floatNeg 11 52 b.toNat = false := by
        simpa [fleafParen, Render.pPostfix] using hp
      have hk : fleafKinds .f64 Render.pPostfix b = [floatMagTok (floatMag 11 52 b.toNat)] := by
        simp [fleafKinds, hp, hneg, floatSignedKinds]
      rw [hk] at h ⊢
      obtain ⟨l, hop⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.FloatParse.frun_operand_float
        (n := n + 5) h
      refine ⟨mkI (.float (floatMag 11 52 b.toNat)) l, hop, ?_⟩
      rw [Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.reloc_signedFloat_false,
        Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.floatWax_f64, hneg]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatRecvParse

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncodeDecompileThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Exe

theorem constI32_bytes_source_compile_of_lowering (b : BitVec 32)
    (hL : ∀ p, SameUpToLoc p (constAst b) →
      Lower.lowerModule p = .ok (constLowered (Literal.intSpelling b))) :
    ∃ bs p, encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      parseString (constText b) = .ok p ∧
      SameUpToLoc p (constAst b) ∧
      RoundTrip.compileCore p = .ok (constI32 b) := by
  obtain ⟨bs, henc, hbytes⟩ := constI32_encode_decompileBytes b
  obtain ⟨p, hp, hsame⟩ := parseString_constText_sameUpToLoc b
  have hlowp := hL p hsame
  have hr := resolveToCore_constLowered (Literal.intSpelling b) b.toNat
    (Literal.intBits_intSpelling (by decide) b)
  rw [toUInt32_toNat_toBitVec] at hr
  have hc : RoundTrip.compileCore p = Lower.lowerModule p >>= resolveToCore := rfl
  refine ⟨bs, p, henc, hbytes, render_constAst b, hp, hsame, ?_⟩
  rw [hc, hlowp]
  exact hr

theorem constI32_bytes_source_compile (b : BitVec 32) :
    ∃ bs p, encodeModule? (constI32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) ∧
      Render.render (constAst b) = .ok (constText b) ∧
      parseString (constText b) = .ok p ∧
      SameUpToLoc p (constAst b) ∧
      RoundTrip.compileCore p = .ok (constI32 b) ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok bs := by
  obtain ⟨bs, p, henc, hbytes, hr, hp, hsame, hcomp⟩ :=
    constI32_bytes_source_compile_of_lowering b (lowerModule_of_sameUpToLoc b)
  refine ⟨bs, p, henc, hbytes, hr, hp, hsame, hcomp, ?_⟩
  rw [hcomp]
  exact henc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

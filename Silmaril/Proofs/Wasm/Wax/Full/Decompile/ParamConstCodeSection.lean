module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeComposeThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeModuleThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExceptBindTransportThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstCodeSection

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constI32_codeSection_eq (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) := by
  obtain ⟨body, hbody, hlen⟩ := constI32_body_bytes_bound b
  have hsmall (n : Nat) (hn : n < 128) : encU n = [UInt8.ofNat n] := by
    rw [encU]
    split
    · rfl
    · omega
  have hentry : ([0] ++ body).length < 128 := by
    change body.length + 1 < 128
    omega
  have hpayload :
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 128 := by
    rw [hsmall 1 (by decide), hsmall _ hentry]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨body, hbody, ?_⟩
  unfold encSection
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hs := encU32_one_byte hpayload
  rw [hs]
  simp only [Except.bind, Except.pure, bind, pure]
  have hu := hsmall _ hpayload
  rw [hu]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstCodeSection

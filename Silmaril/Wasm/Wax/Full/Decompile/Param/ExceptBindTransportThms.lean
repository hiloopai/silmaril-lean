module

public import Silmaril.Wasm.Binaryen.Exe.Encode
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExceptBindTransport
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExceptBindTransport

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

theorem encU32_one_byte {n : Nat} (h : n < 128) :
    encU32 n = .ok [UInt8.ofNat n] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExceptBindTransport.encU32_one_byte h

/-- Transport a certified `Except` success through a dependent bind. -/
theorem except_bind_of_val {ε α β : Type} {p : α → Prop} {X : Except ε (Subtype p)} {v : α}
    (hX : X.map Subtype.val = .ok v) (k : Subtype p → Except ε β) :
    X.bind k = k ⟨v, Proofs.Wasm.Wax.Full.Decompile.Param.ExceptBindTransport.of_val hX⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExceptBindTransport.bind_of_val hX k

/-- Transport a successful production value through one plain `Except` bind. -/
theorem except_bind_of_ok {ε α β : Type} {X : Except ε α} {v : α}
    (hX : X = .ok v) (k : α → Except ε β) : X.bind k = k v :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExceptBindTransport.bind_of_ok hX k

/-- The first empty-section bind used by the production module encoder. -/
theorem empty_section_bind (n : UInt8) :
    (do let s ← encSection n 0 []; pure s) = .ok [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExceptBindTransport.empty_section_bind n

end Silmaril.Wasm.Wax.Full.Decompile.Param

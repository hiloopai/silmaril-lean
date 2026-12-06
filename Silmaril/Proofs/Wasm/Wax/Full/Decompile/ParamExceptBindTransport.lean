module

public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExceptBindTransport

open Silmaril.Wasm.Binaryen.Exe

theorem encU32_one_byte {n : Nat} (h : n < 128) :
    encU32 n = .ok [UInt8.ofNat n] := by
  unfold encU32
  split
  · rw [encU]
    split
    · rfl
    · rename_i hbad
      omega
  · rename_i hbad
    omega

theorem of_val {ε α : Type} {p : α → Prop} {X : Except ε (Subtype p)} {v : α}
    (hX : X.map Subtype.val = .ok v) : p v := by
  cases h : X with
  | error e => rw [h] at hX; cases hX
  | ok x =>
    cases x with
    | mk x hp => simp [h] at hX; cases hX; exact hp

theorem bind_of_val {ε α β : Type} {p : α → Prop} {X : Except ε (Subtype p)} {v : α}
    (hX : X.map Subtype.val = .ok v) (k : Subtype p → Except ε β) :
    X.bind k = k ⟨v, of_val hX⟩ := by
  let q : p v := of_val hX
  change X.bind k = k ⟨v, q⟩
  cases hx : X with
  | error e => rw [hx] at hX; cases hX
  | ok x =>
    cases x with
    | mk x hp =>
      have hv : x = v := by
        rw [hx] at hX
        exact Except.ok.inj hX
      subst v
      simp only [Except.bind]

theorem bind_of_ok {ε α β : Type} {X : Except ε α} {v : α}
    (hX : X = .ok v) (k : α → Except ε β) : X.bind k = k v := by
  rw [hX]
  rfl

theorem empty_section_bind (n : UInt8) :
    (do let s ← encSection n 0 []; pure s) = .ok [] := by
  simp [encSection]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExceptBindTransport

module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Leb.Defs

public section

/-! # LEB128 writers: round trips -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary

open Silmaril.Wasm.Wax.Full.Binary

theorem ulebValue_uleb (n : Nat) : ulebValue (uleb n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [uleb]
    split
    · simp only [ulebValue]
      rw [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    · simp only [ulebValue]
      rw [ih (n / 128) (by omega), Nat.toUInt8, UInt8.toNat_ofNat']
      omega

theorem slebValue_sleb (i : Int) : slebValue (sleb i) = i := by
  induction h : i.natAbs using Nat.strongRecOn generalizing i with
  | _ k ih =>
    rw [sleb]
    split
    · simp only [slebValue]
      rw [Nat.toUInt8, UInt8.toNat_ofNat']
      split <;> omega
    · rename_i hi
      have hlt : (i / 128).natAbs < k := by omega
      have hrec := ih _ hlt (i / 128) rfl
      have hne : sleb (i / 128) ≠ [] := by
        rw [sleb]; split <;> simp
      obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hne
      rw [hbs] at hrec ⊢
      simp only [slebValue]
      rw [hrec, Nat.toUInt8, UInt8.toNat_ofNat']
      omega

theorem ulebValue_sleb (i : Int) (h : 0 ≤ i) : (ulebValue (sleb i) : Int) = i := by
  induction hk : i.natAbs using Nat.strongRecOn generalizing i with
  | _ k ih =>
    rw [sleb]
    split
    · simp only [ulebValue]
      rw [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    · have hrec := ih _ (by omega) (i / 128) (by omega) rfl
      simp only [ulebValue]
      rw [Nat.toUInt8, UInt8.toNat_ofNat']
      push_cast
      omega

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary

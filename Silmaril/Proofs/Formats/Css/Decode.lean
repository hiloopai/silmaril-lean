module

public import Silmaril.Formats.Css.Decode.Defs

/-! # Proofs about decoding stylesheet bytes -/

public section

namespace Silmaril.Proofs.Formats.Css.Decode

open Silmaril.Formats.Css.Decode

theorem utf8Go_ascii (bs : Bytes) (h : ∀ b ∈ bs, b < 0x80) (n : Nat) (hn : bs.length ≤ n) :
    utf8Go n bs = bs.map fun b => Char.ofNat b.toNat := by
  induction bs generalizing n with
  | nil => cases n <;> rfl
  | cons b bs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hb := h b (by simp)
      simp only [utf8Go, decodeOne, hb, ite_true, scalar, List.map_cons]
      rw [ih (fun x hx => h x (by simp [hx])) n (by simpa using hn)]

theorem utf8_ascii (bs : Bytes) (h : ∀ b ∈ bs, b < 0x80) :
    utf8 bs = bs.map fun b => Char.ofNat b.toNat :=
  utf8Go_ascii bs h bs.length (Nat.le_refl _)

theorem filter_clean (cs : List Char) :
    ∀ c ∈ filter cs, c ≠ '\r' ∧ c ≠ '\x0C' ∧ c ≠ '\x00' := by
  induction cs using filter.induct <;> rw [filter] <;> simp_all <;> grind

end Silmaril.Proofs.Formats.Css.Decode

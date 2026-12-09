module

public import Silmaril.Wasm.Wax.Full.Identifier.Defs
public import Mathlib.Data.List.Basic

@[expose] public section

/-! # Wax identifiers stay identifiers under `_n` suffixes

`_` and the ASCII digits are identifier characters after the first
(`Identifier.asciiCont`), and appending to a non-empty tail keeps a leading `_` followed by
at least one more character. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Names.WaxPolicy

open Silmaril.Wasm.Wax.Full.Identifier

theorem cont_of_ascii {c : Char} (h : asciiCont c = true) (hc : c.toNat < 0x80) :
    (if c.toNat < 0x80 then asciiCont c else isXidContinue c.toNat) = true := by
  simp [hc, h]

theorem isValidChars_append {l m : List Char} (hl : isValidChars l = true)
    (hm : ∀ c ∈ m, c.toNat < 0x80 ∧ asciiCont c = true) : isValidChars (l ++ m) = true := by
  have hcont : ∀ c ∈ m,
      (if c.toNat < 0x80 then asciiCont c else isXidContinue c.toNat) = true :=
    fun c hc => cont_of_ascii (hm c hc).2 (hm c hc).1
  cases l with
  | nil => simp [isValidChars] at hl
  | cons c rest =>
    simp only [isValidChars, List.cons_append] at hl ⊢
    split
    · rename_i hc
      simp only [hc, ↓reduceIte] at hl
      split
      · rename_i hu
        simp only [hu, ↓reduceIte] at hl
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true, List.mem_append] at hl ⊢
        refine ⟨fun h0 => hl.1 (List.append_eq_nil_iff.mp h0).1, ?_⟩
        rintro x (hx | hx)
        · exact hl.2 x hx
        · exact hcont x hx
      · rename_i hu
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at hl
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_append] at hl ⊢
        refine ⟨hl.1, ?_⟩
        rintro x (hx | hx)
        · exact hl.2 x hx
        · exact hcont x hx
    · rename_i hc
      simp only [hc, ↓reduceIte] at hl
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_append] at hl ⊢
      refine ⟨hl.1, ?_⟩
      rintro x (hx | hx)
      · exact hl.2 x hx
      · exact hcont x hx

theorem digit_ascii {c : Char} (h : c.isDigit = true) : c.toNat < 0x80 ∧ asciiCont c = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · have : c.val.toNat ≤ 57 := UInt32.le_iff_toNat_le.mp h.2
    simp only [Char.toNat]; omega
  · simp only [asciiCont, asciiStart, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inr ⟨h.1, h.2⟩))

theorem isValid_suffix (s : String) (n : Nat) (h : isValid s = true) :
    isValid (s ++ "_" ++ toString n) = true := by
  unfold isValid at h ⊢
  simp only [String.toList_append, List.append_assoc]
  apply isValidChars_append h
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with hc | hc
  · simp at hc; subst hc; exact ⟨by decide, rfl⟩
  · simp only [toString, Nat.toList_repr] at hc
    exact digit_ascii (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Names.WaxPolicy

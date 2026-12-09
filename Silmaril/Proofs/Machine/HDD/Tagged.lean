module

public import Silmaril.Machine.HDD.Tagged.Defs
public import Silmaril.Machine.HDD.Thms
public import Silmaril.Prelude.Bytes.Tagged.Thms

/-! Proofs for `Silmaril.Machine.HDD.Tagged.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Machine.HDD.Tagged

open Silmaril Silmaril.Machine.HDD

universe u

variable {pageLog : Nat} {α : Type u} {n : Nat}

theorem denotes_of_denotesCheck {w : Nat} {f : File pageLog} {t : TBytes α n}
    (h : File.denotesCheck w f t = true) : f.Denotes t := by
  simp only [File.denotesCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hl, hs⟩ := h
  have := KBytes.toList_eq_of_sameBytes w _ _ (File.wf_readRange f 0 n)
    (TBytes.wf_toKBytes t) hs
  rw [File.toList_readRange, TBytes.toList_toKBytes, List.drop_zero,
    List.take_of_length_le (by rw [File.length_toList, hl]; exact Nat.le_refl _)] at this
  exact ⟨hl, this⟩

theorem denotes_readByte {f : File pageLog} {t : TBytes α n} (h : f.Denotes t) (i : Nat) :
    f.readByte i = if hi : i < n then t.toFn ⟨i, hi⟩ else 0 := by
  rw [File.readByte_eq, h.2]
  split
  · next hi =>
    rw [TBytes.toFn_eq, List.getElem?_eq_getElem (by rw [TBytes.length_bytes]; exact hi)]
    rfl
  · next hi =>
    rw [List.getElem?_eq_none (by rw [TBytes.length_bytes]; omega)]
    rfl

end Silmaril.Proofs.Machine.HDD.Tagged

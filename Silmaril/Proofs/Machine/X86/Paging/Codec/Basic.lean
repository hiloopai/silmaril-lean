module

public import Silmaril.Machine.X86.Paging.Codec.Defs

public section

namespace Silmaril.Proofs.Machine.X86.Paging.Codec

open Silmaril.Machine.X86.Paging Silmaril.Machine.X86.Paging.Codec

theorem base_fits_iff (p : Profile) (s : Size) (w : BitVec 64) :
    base s w + s.bytes ≤ 2 ^ p.maxPhyAddr ↔ w.toNat % 2 ^ 52 < 2 ^ p.maxPhyAddr := by
  have small : 12 + 9 * s.level ≤ 32 := by cases s <;> decide
  have h : 2 ^ p.maxPhyAddr % s.bytes = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (Nat.le_trans small p.minimum))
  unfold base
  cases s <;> simp only [Size.bytes, span, Size.level] at h ⊢ <;> omega

theorem decode_ok_iff (p : Profile) (n : Nat) (w : BitVec 64) (e : Entry p n) :
    decode p n w = .ok e ↔ Encodes p n w e := by
  unfold decode Encodes
  cases w.getLsbD 0
  · simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq, Bool.false_eq_true,
      false_and, true_and, or_false]
    exact eq_comm
  simp only [Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    false_and, true_and, false_or]
  by_cases hx : (w.getLsbD 63 && !p.nxe) = true
  · simp_all
  have allowed : w.getLsbD 63 = false ∨ p.nxe = true := by
    cases h : w.getLsbD 63 <;> simp_all
  rw [ite_eq_right hx, and_iff_right allowed]
  cases layout p (w.getLsbD 7) n with
  | error err => simp
  | ok l =>
    simp only [Except.ok.injEq]
    constructor
    · intro h
      split at h
      · contradiction
      rename_i hp
      cases hf : Frame.ofBase? p l.size (base l.size w) with
      | none => simp [hf] at h
      | some f =>
        have hb : f.base = base l.size w := by
          unfold Frame.ofBase? at hf
          split at hf <;> cases hf
          rfl
        have fits := f.fits
        rw [hb] at fits
        simp only [hf, Except.ok.injEq] at h
        exact ⟨(base_fits_iff ..).mp fits, l, f, rfl, by omega, hb, h.symm⟩
    · rintro ⟨_, _, f, rfl, hp, hb, rfl⟩
      simp [hp, ← hb, Frame.ofBase?, f.aligned, f.fits]

end Silmaril.Proofs.Machine.X86.Paging.Codec

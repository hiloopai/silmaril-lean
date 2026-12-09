module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerCheck.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeSound

@[expose] public section

/-! # Lowering commutation, per source: soundness of the checker -/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

theorem sameCore_sound {a b : Wasm.Module} (h : sameCore a b = true) : a = b := by
  unfold sameCore at h
  split at h
  · next x y hx hy =>
    have hxy : x = y := by simpa using h
    subst hxy
    exact Binary.Core.functional (Binaryen.Exe.encodeModule?_sound hx)
      (Binaryen.Exe.encodeModule?_sound hy)
  · cases h

/-- **Soundness of the per-source lowering check.** -/
theorem checkSourceLower_sound {s : String} (h : checkSourceLower s = true) {m : Wax.Module}
    {w : Wasm.Module} (hm : Wax.parseString s = .ok m) (hw : Wax.lowerValid m = .ok w) :
    ∃ y, Full.parseString s = .ok y ∧ retractModule y = some (normModule m) ∧
      fullLowerCore y = .ok w := by
  simp only [checkSourceLower, hm, hw] at h
  split at h
  · cases h
  · next y hy =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hr, hl⟩ := h
    split at hl
    · next w' hw' => exact ⟨y, hy, hr, by rw [hw', sameCore_sound hl]⟩
    · cases hl

end Silmaril.Wasm.Wax.Full.Fragment

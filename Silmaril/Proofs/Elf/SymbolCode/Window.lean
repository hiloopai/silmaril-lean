module

public import Silmaril.Elf.SymbolCode.Window.Defs
import Silmaril.Prelude.Bytes.Thms

@[expose] public section

namespace Silmaril.Proofs.Elf.SymbolCode

open Silmaril Silmaril.Elf.SymbolCode

theorem win_adjacent {t : KBytes} {a b c : Nat} {x y : List UInt8}
    (h₁ : Win t a b x) (h₂ : Win t b c y) : Win t a c (x ++ y) := by
  obtain ⟨ht, hab, -, hx⟩ := h₁
  obtain ⟨-, hbc, hc, hy⟩ := h₂
  refine ⟨ht, by omega, hc, ?_⟩
  rw [← hx, ← hy, show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

theorem win_length {t : KBytes} {lo hi : Nat} {bs : List UInt8} (h : Win t lo hi bs) :
    bs.length = hi - lo := by
  obtain ⟨ht, h1, h2, h3⟩ := h
  rw [← h3, List.length_take, List.length_drop, KBytes.length_toList t ht]; omega

theorem readLE_of_win {t : KBytes} {lo hi : Nat} {bs : List UInt8} (h : Win t lo hi bs) :
    t.readLE lo (hi - lo) = some (KBytes.leVal bs) := by
  obtain ⟨ht, h1, h2, h3⟩ := h
  rw [KBytes.readLE_eq t ht, KBytes.length_toList t ht, h3]
  simp [show lo + (hi - lo) ≤ t.len by omega]

end Silmaril.Proofs.Elf.SymbolCode

module

public import Silmaril.Elf.SymbolCode.Window.Defs

import Silmaril.Proofs.Elf.SymbolCode.Window

public section

namespace Silmaril.Elf.SymbolCode

/-- **Checked join**: windows that meet at `b` give the window `[a, c)` (bytes first). -/
theorem win_adjacent {t : KBytes} {a b c : Nat} {x y : List UInt8}
    (h₁ : Win t a b x) (h₂ : Win t b c y) : Win t a c (x ++ y) :=
  Proofs.Elf.SymbolCode.win_adjacent h₁ h₂

theorem win_length {t : KBytes} {lo hi : Nat} {bs : List UInt8} (h : Win t lo hi bs) :
    bs.length = hi - lo :=
  Proofs.Elf.SymbolCode.win_length h

/-- A window is a little-endian read of the root. -/
theorem readLE_of_win {t : KBytes} {lo hi : Nat} {bs : List UInt8} (h : Win t lo hi bs) :
    t.readLE lo (hi - lo) = some (KBytes.leVal bs) :=
  Proofs.Elf.SymbolCode.readLE_of_win h

end Silmaril.Elf.SymbolCode

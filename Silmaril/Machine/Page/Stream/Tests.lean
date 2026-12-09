module

import Silmaril.Machine.Page.Stream.Thms

/-! # Kernel regressions for compressed machine page lowering -/

namespace Silmaril.Machine.Page

open Silmaril.Streams StreamLowering

private def page : Page 1 := .branch (.uniform 0x81) (.uniform 0x40)

example : (toFiniteRaw page).bitLength = 16 ∧ (toBytes page).get 0 = 0x81 ∧
    (toBytes page).get 1 = 0x40 ∧ (toBytes page).get 2 = 0 := by decide +kernel

example : (toBits page).get 7 = true ∧ (toBits page).get 8 = false ∧
    (toBits page).get 9 = true ∧ (toBits page).get 16 = false := by decide +kernel

example : (toBitRanges page).get 0 16 = 0x8140 ∧
    (toByteRanges page).get 0 2 = 0x4081 := by decide +kernel

end Silmaril.Machine.Page

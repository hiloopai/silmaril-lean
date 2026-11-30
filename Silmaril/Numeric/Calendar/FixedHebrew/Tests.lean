module

import Silmaril.Numeric.Calendar.FixedHebrew.Thms
meta import Silmaril.Numeric.Calendar.FixedHebrew.Defs
meta import Silmaril.Numeric.Julian.Defs

open Silmaril.Numeric
open Calendar.FixedHebrew

-- The civil epoch on the shared scale, cross-checked with the Julian label.
#guard (⟨1, 7, 1⟩ : CivilDate).toEpochDay? amEpoch = some (-2092590)
#guard DayIndex.toFixedDay amEpoch = -1373427
#guard (⟨-3760, 10, 7⟩ : Julian.CivilDate).toEpochDay? = some amEpoch
#guard (⟨1, 7, 1⟩ : CivilDate).toGregorian? amEpoch = some ⟨-3760, 9, 7⟩
#guard DayIndex.weekday amEpoch = 1
#guard (⟨1, 7, 1⟩ : CivilDate).toEpochDay? 100 = some 100
#guard (⟨2, 7, 1⟩ : CivilDate).toEpochDay? 100 = some 455

-- Complete common year and deficient leap year. Nisan does not change the AM year.
#guard !isLeapYear 5783 && isLeapYear 5784
#guard daysInYear 5783 = 355
#guard daysInYear 5784 = 383
#guard (⟨5783, 12, 29⟩ : CivilDate).toGregorian? amEpoch = some ⟨2023, 3, 22⟩
#guard (⟨5783, 1, 1⟩ : CivilDate).toGregorian? amEpoch = some ⟨2023, 3, 23⟩
#guard (⟨5784, 12, 30⟩ : CivilDate).toGregorian? amEpoch = some ⟨2024, 3, 10⟩
#guard (⟨5784, 13, 1⟩ : CivilDate).toGregorian? amEpoch = some ⟨2024, 3, 11⟩

-- Cheshvan can have 30 days. Kislev ends at day 29 in AM 5784.
#guard (⟨5783, 8, 30⟩ : CivilDate).toGregorian? amEpoch = some ⟨2022, 11, 24⟩
#guard daysInMonth 5784 8 = 29
#guard (⟨5784, 9, 29⟩ : CivilDate).toGregorian? amEpoch = some ⟨2023, 12, 12⟩
#guard (⟨5784, 10, 1⟩ : CivilDate).toGregorian? amEpoch = some ⟨2023, 12, 13⟩

-- 5786's raw Monday molad passes Molad Zaken's threshold, giving a Tuesday start.
#guard Internal.moladParts 5786 % 25920 = 19627
#guard Internal.startOffset 5786 = Internal.moladParts 5786 / 25920 + 1
#guard (⟨5785, 6, 29⟩ : CivilDate).toEpochDay? amEpoch = some 20353
#guard (⟨5786, 7, 1⟩ : CivilDate).toEpochDay? amEpoch = some 20354
#guard (⟨5786, 7, 1⟩ : CivilDate).toGregorian? amEpoch = some ⟨2025, 9, 23⟩
#guard (⟨5786, 7, 1⟩ : CivilDate).toOrdinal? amEpoch = some ⟨2025, 266⟩
#guard (⟨5786, 7, 1⟩ : CivilDate).toWeek? amEpoch = some ⟨2025, 39, 2⟩

-- GaTRaD followed by Lo ADU Rosh, and BeTuTaKPaT alone.
#guard Internal.startOffset 5789 = Internal.moladParts 5789 / 25920 + 2
#guard (⟨5789, 7, 1⟩ : CivilDate).toEpochDay? amEpoch = some 21448
#guard Internal.startOffset 5766 = Internal.moladParts 5766 / 25920 + 1
#guard (⟨5766, 7, 1⟩ : CivilDate).toEpochDay? amEpoch = some 13060

-- Invalid years, month numbers, absent Adar II and out-of-range days.
#guard (⟨0, 7, 1⟩ : CivilDate).toEpochDay? amEpoch = none
#guard (⟨-1, 7, 1⟩ : CivilDate).toEpochDay? amEpoch = none
#guard (⟨5784, 0, 1⟩ : CivilDate).toEpochDay? amEpoch = none
#guard (⟨5784, 14, 1⟩ : CivilDate).toEpochDay? amEpoch = none
#guard (⟨5784, 7, 0⟩ : CivilDate).toEpochDay? amEpoch = none
#guard (⟨5783, 12, 30⟩ : CivilDate).toEpochDay? amEpoch = none
#guard (⟨5783, 13, 1⟩ : CivilDate).toEpochDay? amEpoch = none
#guard (⟨5784, 9, 30⟩ : CivilDate).toGregorian? amEpoch = none

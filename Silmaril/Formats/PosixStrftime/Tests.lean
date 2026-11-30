module

import Silmaril.Formats.PosixStrftime.Thms
meta import Silmaril.Formats.PosixStrftime.Defs

namespace Silmaril.Formats.PosixStrftime

private def leapDay : BrokenDown := ⟨⟨2024, 2, 29⟩, 7, 8, 9⟩
private def posix : Context := ⟨.posix, none, none⟩

example : compile "%%%Y" = .ok [.conversion .percent, .conversion .year] := rfl
example : compile "%" = .error .danglingPercent := rfl
example : compile "x\x00%Y" = .error .nulInPattern := rfl
example : compile "%s" = .error (.outsideProfile 's') := rfl
example : compile "%04Y" = .error (.outsideProfile '0') := rfl
example : compile "%Od" = .error (.outsideProfile 'O') := rfl
example : compile "%:z" = .error (.outsideProfile ':') := rfl

#guard format posix leapDay "%Y-%m-%dT%H:%M:%SZ %p %%" = .ok "2024-02-29T07:08:09Z AM %"
#guard format posix { leapDay with second := 60 } "%T" = .ok "07:08:60"
#guard format posix { leapDay with second := 61 } "%T" = .error .invalidClock
#guard format posix { leapDay with date := ⟨2023, 2, 29⟩ } "%F" = .error .invalidDate
#guard format posix { leapDay with date := ⟨999, 1, 1⟩ } "%F" = .error (.yearOutOfRange 999)
#guard format posix { leapDay with date := ⟨1000, 1, 1⟩ } "%F" = .ok "1000-01-01"
#guard format posix { leapDay with date := ⟨9999, 12, 31⟩ } "%F" = .ok "9999-12-31"
#guard format posix { leapDay with date := ⟨10000, 1, 1⟩ } "%F" = .error (.yearOutOfRange 10000)
#guard format posix leapDay "[%z][%Z]" = .ok "[][]"
#guard format { posix with offset := some ⟨0, by decide⟩ } leapDay "%z" = .ok "+0000"

#guard format { posix with offset := some ⟨345, by decide⟩, zone := some ⟨"NPT", by decide⟩ }
    { leapDay with hour := 12, minute := 53 } "%FT%T %z %Z %p %%" =
    .ok "2024-02-29T12:53:09 +0545 NPT PM %"

#guard format { posix with offset := some ⟨-210, by decide⟩, zone := some ⟨"NST", by decide⟩ }
    { leapDay with hour := 3, minute := 38 } "%FT%T %z %Z %p %%" =
    .ok "2024-02-29T03:38:09 -0330 NST AM %"

end Silmaril.Formats.PosixStrftime

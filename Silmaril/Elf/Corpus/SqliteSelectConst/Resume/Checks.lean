module

meta import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Defs

/-! Exercise the first-return scheduler without providing PC lists.
An equal adjacent row still counts as a yield. -/

open Silmaril.Elf.Corpus.SqliteSelectConst Silmaril.Elf.Corpus.SqliteSelectConst.Resume
open Silmaril.Formats.Sqlite.Vdbe.Boundary

private meta def threeSteps (a b : Int32) : Option (List Event) := do
  let (x, r) ← native (twoInitial a b)
  let (y, s) ← native r
  let (z, _) ← native s
  return [x, y, z]

#guard threeSteps (-2147483648) 2147483647 = some [intRow (-2147483648), intRow 2147483647, .halt 0]
#guard threeSteps 0 0 = some [intRow 0, intRow 0, .halt 0]
#guard threeSteps 7 (-9) = some [intRow 7, intRow (-9), .halt 0]
#guard (untilReturn 231 (twoInitial 1 2)).isNone
#guard (untilReturn 232 (twoInitial 1 2)).isSome

/-- Poison the old stack, preserving the caller's return slot. -/
private meta def resumeWithScratch : Option Event := do
  let (_, r) ← native (twoInitial 1 2)
  let bytes := Silmaril.Process.Memory.install r.ms.bytes 0x40f000 (List.replicate 0x1008 0xff)
  return (← native { r with ms := { r.ms with bytes } }).1

#guard resumeWithScratch = some (intRow 2)

module

import Silmaril.Dwarf.Names.Index.Thms
meta import Silmaril.Dwarf.Names.Index.Defs

open Silmaril.Dwarf.Names.Index Silmaril.Dwarf.Wire

private def units : Units := ⟨[11, 77], [133], [222]⟩
example : units.owner none none = none := by decide +kernel
example : units.owner (some 1) none = some (.cu 77) := by decide +kernel
example : units.owner none (some 0) = some (.tu 133) := by decide +kernel
example : units.owner (some 0) (some 1) = some (.foreign 222 (some 11)) := by decide +kernel
example : units.owner (some 0) (some 0) = none := by decide +kernel
example : units.owner none (some 2) = none := by decide +kernel

-- A single name for three entries, including a type hash and a nameless parent.
-- The pool starts with the nameless record at offset zero, before a gap.
private def fixture (e : Endian) (f : Format) (parent tu : UInt8) (suffix : List UInt8) :=
  let layouts : List UInt8 :=
    [1, 0x39, 1, 0xb, 3, 0x11, 0, 0,
     2, 0x13, 1, 0xb, 3, 0x15, 4, 0xf, 5, 7, 0, 0,
     3, 0x13, 2, 0xb, 3, 0x11, 0, 0, 0, 0xaa]
  let body := encode e 2 5 ++ [0, 0] ++
    [2, 1, 1, 0, 1, layouts.length, 0].flatMap (encode e 4) ++
    [11, 77, 133].flatMap (encode e f.offsetSize) ++ encode e 8 222 ++
    [0, 4].flatMap (encode e f.offsetSize) ++ layouts ++
    [1, 1, 22, 0xaf, 2, 1, 25, parent] ++ encode e 8 0x1234567890abcdef ++
    [3, 0, 30, 3, tu, 40] ++ suffix
  Cursor.ofBytes ⟨(lengthBytes e f body.length ++ body ++ [0]).toArray⟩

private def parsed (e : Endian) (f : Format) (parent tu : UInt8) (suffix : List UInt8)
    (str : ByteArray := ⟨#[65, 0]⟩) :=
  (read e str).run (fixture e f parent tu suffix)

private def good (e : Endian) (f : Format) : Bool :=
  match parsed e f 0 1 [0] with
  | .ok (t, d) =>
    t.lookup [65] == [
      ⟨4, 16, 0x13, .cu 77, 25, .entry 0, some 0x1234567890abcdef⟩,
      ⟨16, 19, 0x13, .tu 133, 30, .absent, none⟩,
      ⟨19, 22, 0x13, .foreign 222 none, 40, .absent, none⟩] &&
    t.nameless == [⟨0, 3, 0x39, .cu 77, 22, .absent, none⟩] && d.bytes == [0]
  | .error _ => false

#guard good .little .dwarf32
#guard good .little .dwarf64
#guard good .big .dwarf32
#guard good .big .dwarf64
#guard !(parsed .little .dwarf32 0 1 []).isOk
#guard !(parsed .little .dwarf32 0 1 [128, 0]).isOk
#guard !(parsed .little .dwarf32 0 2 [0]).isOk
#guard !(parsed .little .dwarf32 0 1 [0] ⟨#[65]⟩).isOk
#guard !(parsed .little .dwarf32 22 1 [0]).isOk
#guard !(parsed .little .dwarf32 23 1 [0]).isOk
#guard !(parsed .little .dwarf32 5 1 [0]).isOk

example : BucketValid [1, 3, 2] 2 (1, 1) := by decide +kernel
example : ¬BucketValid [1, 2, 3] 2 (1, 1) := by decide +kernel
example : ¬BucketValid [1, 3, 2] 2 (2, 1) := by decide +kernel

-- Greek uppercase and lowercase sigma have the same hash but different hits.
private def upper : List UInt8 := [0xce, 0xa3]
private def lower : List UInt8 := [0xcf, 0x83]
private def greek (n : Nat) : Entry := ⟨n, n + 2, 0x2e, .cu 0, n + 12, .absent, none⟩
private def collision : Table :=
  ⟨.dwarf32, ⟨[0], [], []⟩, [], [1], [0x598577, 0x598577], 64,
    [⟨upper, 0, 0, 3, [greek 0]⟩, ⟨lower, 3, 3, 6, [greek 3]⟩], []⟩

#guard decide collision.Valid
#guard !decide (Table.Valid { collision with hashes := [0x598577, 0] })
example : collision.lookup upper = [greek 0] := by decide +kernel
example : collision.lookup lower = [greek 3] := by decide +kernel

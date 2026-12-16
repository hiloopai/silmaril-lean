module

import Silmaril.Dwarf.Location.Pieces.Thms
meta import Silmaril.Dwarf.Location.Pieces.Defs

/-! # Mixed conditional, typed, implicit and unavailable pieces -/

namespace Silmaril.Dwarf.Location.Pieces.Tests

private def ctx : Context :=
  { version := .v5, size := .word,
    typeAt := fun off => if off == 20 then some ⟨off, .byte, true⟩ else none }

private def machine (x : Nat) : Machine :=
  { size := .word, pc := 32, cfa := some 12, reg := fun _ => some x,
    mem := fun a => if a == 2 then some 0x7a else none }

-- Branch to the alternate literal, then join at the first byte of the suffix.
private def choice : List UInt8 := [0x70, 0, 0x28, 4, 0, 0x31, 0x2f, 1, 0, 0x32]
private def mixed : List UInt8 :=
  choice ++ [0xa8, 20, 0x9f, 0x93, 1, 0xa4, 20, 1, 0x93, 0x9f, 0x9d, 4, 4]

private def test (bs : List UInt8) (x bits v : Nat) (fuel := 20) : Except Control.Error Bool := do
  check (← decode ctx bs) (machine x) none fuel ⟨bits, v, none⟩

private def failed {α : Type} : Except Control.Error α → Option Control.Error
  | .ok _ => none
  | .error err => some err

#guard (test mixed 0 12 0x901).toOption == some true
#guard (test mixed 1 12 0x902).toOption == some true
#guard (test mixed 1 12 0x901).toOption == some false
#guard failed (test mixed 1 12 0x902 2) == some .exhausted
-- Reinterpret with equal widths, then sign extend the narrowed signed byte.
#guard (test (choice ++ [0x23, 0xfd, 1, 0xa8, 20, 0xa9, 20, 0xa8, 0, 0x9f])
  1 32 0xffffffff).toOption == some true
#guard failed (decode ctx [0x2f, 2, 0, 0xa8, 20, 0xa8, 0, 0x9f]) == some .badProgram
#guard failed (test mixed 1 8 2) == some (.fault .invalidWidth)
#guard (test (choice ++ [0xa6, 1, 20, 0x9f]) 1 8 122).toOption == some true
#guard failed (test (choice ++ [0xa6, 1, 20, 0x9f]) 0 8 0) == some (.fault (.missingByte 1))
#guard (test [0x9e, 2, 0x93, 0x9d, 0x93, 2] 0 16 0x9d93).toOption == some true
#guard (test [0x93, 1, 0x50, 0x93, 1] 3 16 768).toOption == some false
#guard (test [] 0 8 0).toOption == some false
#guard failed (test [0x31, 0x9f, 0x93, 1, 0x12, 0x9f, 0x93, 1] 1 16 257) == some .underflow
#guard failed (decode ctx [0x2f, 2, 0, 0x93, 1, 0x50, 0x93, 1]) == some .badProgram
#guard failed (decode ctx [0x2f, 1, 0, 0xa8, 20, 0x9f]) == some .badProgram
#guard failed (decode ctx (choice ++ [0xa9, 20, 0x9f])) == some (.decode .badDescription)
#guard failed (decode ctx [0x93, 0]) == some (.decode .badWidth)
#guard failed (decode ctx [0x93, 1, 0x51]) == some (.decode .badDescription)
#guard failed (decode ctx [0x93, 1, 0xff]) == some (.decode (.unsupportedOp 0xff))
#guard failed (decode ctx [0x93, 0x80]) == some (.decode (.wire .truncated))

private def cur (bs : List UInt8) : Wire.Cursor := Wire.Cursor.ofBytes ⟨bs.toArray⟩
private def active (bs : List UInt8) (base : Nat) : Except Control.Error Bool :=
  let ls : Locals := ⟨ctx, [(⟨32, 33⟩, cur mixed), (⟨31, 33⟩, cur bs)], some (cur [0xff])⟩
  checkAtPC ls (.single (.whole (.memory .cfa))) [⟨30, 35⟩] (machine 1) base 10 ⟨12, 0x902, none⟩

#guard (active mixed 12).toOption == some true
#guard (active mixed 11).toOption == some false
#guard (active [] 12).toOption == some false
#guard failed (active [0xff] 12) == some (.decode (.unsupportedOp 0xff))

-- The default is not interpreted until the bounded row ceases to apply.
private def packed (pc : Nat) : Except Control.Error Bool := do
  let payload := [4, 32, 33, UInt8.ofNat mixed.length] ++ mixed ++ [5, 1, 255, 0]
  let header := Wire.encode .little 4 (8 + payload.length) ++ [5, 0, 4, 0, 0, 0, 0, 0]
  let ls ← (readList ctx (cur (header ++ payload)) (.direct ⟨.loclists, 12⟩) (some 0)).mapError .decode
  let m := { machine 1 with pc }
  checkAtPC ls (.single (.whole (.memory .cfa))) [⟨32, 35⟩] m 12 10 ⟨12, 0x902, none⟩

#guard (packed 32).toOption == some true
#guard failed (packed 33) == some (.decode (.unsupportedOp 255))
#guard (packed 35).toOption == some false

private def direct : Local :=
  ⟨.word, .inr [⟨.direct (.register 1), 4, 0⟩, ⟨.direct (.implicit [0xbc]), 4, 4⟩]⟩

example : TrueWithin direct (machine 5) none 0 ⟨8, 0xb5, none⟩ := by
  apply (check_iff ..).mp
  rfl

end Silmaril.Dwarf.Location.Pieces.Tests

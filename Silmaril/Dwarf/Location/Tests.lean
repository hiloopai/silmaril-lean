module

import Silmaril.Dwarf.Location.Thms
import Silmaril.Dwarf.Location.Pieces.Tests

/-! # A register-to-frame spill and a split local, through the public API -/

namespace Silmaril.Dwarf.Location.Tests

private def m (pc : Nat) : Machine where
  size := .double
  pc := pc
  reg r := if r == 5 then some 42 else none
  mem a := if a == 96 then some 42 else none
  cfa := some 104

private def copies : Locations where
  entries := [⟨⟨10, 21⟩, .whole (.register 5)⟩, ⟨⟨20, 30⟩, frameSlot (-8)⟩]
  fallback := some (.whole .absent)

private def scope : List Span := [⟨10, 40⟩]
private def source : Expected := ⟨8, 42, none⟩

private def plan : Plan := ⟨.double, .single (.whole (.memory .cfa)), copies⟩

example : Corresponds (fun _ : Bool => True) (fun b => m (if b then 19 else 20))
    (fun _ => 104) (fun _ => source) scope plan := by
  apply (corresponds_iff ..).mpr
  intro b _
  cases b <;> rfl

example : AtPCTrue scope copies (m 20) (some 104) source := by
  apply (verifyAtPC_iff ..).mp
  rfl

example : verifyAtPC scope copies (m 30) (some 104) source = .ok false := by rfl

example : verifyAtPC scope copies (m 19) none source = .ok true := by rfl

example : verifyAtPC scope copies (m 20) none source = .error .missingFrame := by rfl

example : verifyAtPC scope copies (m 20) (some 104)
    { source with layout := some [⟨.register 5, 8, 0⟩] } = .ok false := by rfl

example : verifyFrameLocal (.whole (.memory .cfa)) (frameSlot (-8)) (m 20) 105 source =
    .ok false := by rfl

example : verify (frameSlot (-8)) (m 20) (some 104) ⟨16, 42, none⟩ =
    .error (.missingByte 97) := by rfl

private def split (high : Simple) : Description :=
  .composite [⟨.register 5, 4, 0⟩, ⟨high, 4, 4⟩]

example : verify (split (.implicit [0x2f])) (m 20) none source = .ok true := by rfl

example : verify (split .absent) (m 20) none source = .ok false := by rfl

private def signedByte : IntegerType := ⟨18, .byte, true⟩

example : (Expr.convert .generic (.constant signedByte 255)).eval (m 20) none =
    .ok (2 ^ 64 - 1) := by rfl

example : (Expr.reinterpret .generic (.constant signedByte 255)).eval (m 20) none =
    .error .invalidWidth := by rfl

example : Binary.lt.apply .word 0xffffffff 1 = .ok 1 := by rfl

end Silmaril.Dwarf.Location.Tests

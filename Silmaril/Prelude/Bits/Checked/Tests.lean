module

import Silmaril.Prelude.Bits.Checked.Thms

/-! Kernel examples for checked offsets and the distinction between bit offsets
and empty-window boundaries. No native evaluator is used. -/

namespace Silmaril.KBits.CheckedTests
open Silmaril.KBits

private def bytes : KBytes := .leaf 2 0x0180
private def bits : KBits := ofKBytes bytes

example : ofKBytes? bytes = some bits := rfl
example : ofKBytes? (.node 99 bytes bytes) = none := rfl
example : bits.get? 0 = some true := rfl
example : bits.get? 7 = some false := rfl
example : bits.get? 8 = some false := rfl
example : bits.get? 15 = some true := rfl
example : bits.get? 16 = none := rfl
example : bits.read? 0 1 = some 0x80 := rfl
example : bits.read? 15 2 = none := rfl
example : bits.read? 16 0 = some 0 := rfl
example : bits.slice? 16 0 = some (leaf 0 0) := rfl
example : bits.slice? 17 0 = none := rfl
example : (empty.get? 0, empty.read? 0 0) = (none, some 0) := rfl

/-- An unaligned seam, with final low padding zero in the exported byte. -/
private def rope : KBits := ofList [true, false, true] ++ ofList [true, true, false, false, true]
example : rope.get? 2 = some true := rfl
example : rope.get? 3 = some true := rfl
example : rope.read? 1 6 = some 0x70 := rfl
example : (rope.slice 1 6).get? 5 = rope.get? 6 := rfl
example : (rope.window 1 6).bytes.toList = [0x70] := rfl
example : ofList (leaf 3 0xFF).toList = leaf 3 0xE0 := rfl
example : ofList (leaf 3 0xA0).toList = leaf 3 0xA0 := rfl

#print axioms Silmaril.KBits.get?_eq
#print axioms Silmaril.KBits.toList_slice_slice
#print axioms Silmaril.KBits.ofList_toList_leaf

end Silmaril.KBits.CheckedTests

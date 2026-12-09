module

import Silmaril.Formats.Binary.CanonicalULEB128.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Kernel-checked boundary cases and an axiom audit of the public codec laws. -/

namespace Silmaril.Formats.Binary.CanonicalULEB128

private def maxOctets : List UInt8 := List.replicate 9 0xff ++ [0x01]

example : (encode 0).toList = [0x00] := by decide +kernel
example : (encode 127).toList = [0x7f] := by decide +kernel
example : (encode 128).toList = [0x80, 0x01] := by decide +kernel
example : (encode 0xffffffffffffffff).toList = maxOctets := by decide +kernel

example : readExact (.ofList [0x00]) = .ok 0 := rfl
example : readExact (.ofList [0x7f]) = .ok 127 := rfl
example : readExact (.ofList [0x80, 0x01]) = .ok 128 := rfl
example : readExact (.ofList maxOctets) = .ok 0xffffffffffffffff := rfl
example : readPrefix (.ofList [0xff, 0x80, 0x01, 0x80]) 1 = .ok (128, 3) := rfl
example : readExact (.ofList (maxOctets ++ [0x00])) = .error .trailingBytes := rfl

example : readExact .empty = .error .truncated := rfl
example : readExact (.ofList [0x80]) = .error .truncated := rfl
example : readExact (.replicate 9 0x80) = .error .truncated := rfl
example : readExact (.replicate 10 0x80) = .error .overflow := rfl
example : readExact (.ofList (List.replicate 10 0x80 ++ [0x01])) = .error .overflow := rfl
example : readExact (.ofList (List.replicate 9 0x80 ++ [0x02])) = .error .overflow := rfl
example : readExact (.ofList [0x81, 0x00]) = .error .noncanonical := rfl
example : readExact (.ofList (List.replicate 9 0xff ++ [0x00])) = .error .noncanonical := rfl

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``Wire, ``encode, ``readPrefix, ``readExact, ``readPrefix_ok_iff,
      ``wire_iff_encode, ``readPrefix_eq_encode, ``readPrefix_encode, ``readExact_ok_iff] do
    for axiomName in ← collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "{decl} transitively uses {axiomName}"

end Silmaril.Formats.Binary.CanonicalULEB128

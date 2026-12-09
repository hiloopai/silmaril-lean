module

import Silmaril.Machine.BPF.Core.Thms
meta import Silmaril.Machine.BPF.Core.Layouts
import Silmaril.Machine.BPF.BTF.Defs
meta import Silmaril.Machine.BPF.BTF.Defs
import Silmaril.Machine.BPF.ISA.Wire
meta import Silmaril.Machine.BPF.ISA.Wire
import all Init.Data.List.Control
import all Init.Data.List.SplitOn.Basic

/-! # Offline CO-RE vectors

Synthetic graph pairs and raw instructions. The examples are kernel-checked.
The guards exercise additional branches of the executable model.
-/

namespace Silmaril.Machine.BPF.Core.Checks
open BTF Layouts
local instance {α : Type} [BEq α] : BEq (Result α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def bytes (s : String) : Symbol := s.toUTF8.data.toList

#guard essential (bytes "a___b___c") == bytes "a___b"
#guard essential (bytes "a____b") == bytes "a____b"
#guard essential (bytes "___a___") == bytes "___a___"
#guard parseIndices (bytes "0:12:3") == .ok [0, 12, 3]
#guard ["", ":0", "0:", "1::2", "-1", "1a", "2147483648"].all fun s =>
  parseIndices (bytes s) == .error .badAccess
#guard parseIndices (List.flatten (List.replicate 64 [48, 58]) ++ [48]) == .error .tooDeep

def result (src dst : Graph) (k : CoreKind) (access : Nat := 5) (id : Nat := 2)
    (p : Profile := {}) : Result (Nat × Nat × Bool × Bool) :=
  (resolve src dst p ⟨0, id, access, k⟩).map fun res =>
    let d := res.decision
    (d.original.val, d.target.val, d.original.validate, d.poison)

def wider := destination 8 8
def moved := destination 4 4
def absent : Graph := ⟨[], [0]⟩

#guard result source wider .fieldByteOffset == .ok (0, 8, true, false)
#guard result source wider .fieldByteSize == .ok (4, 8, true, false)
#guard result source wider .fieldExists == .ok (1, 1, true, false)
#guard result source wider .typeIdTarget 11 == .ok (2, 3, false, false)
#guard result source absent .typeIdLocal 11 == .ok (2, 2, false, false)
#guard result source wider .typeExists 11 == .ok (1, 1, true, false)
#guard result source wider .typeSize 11 == .ok (4, 16, true, false)
#guard result source wider .typeMatches 11 == .ok (1, 0, true, false)
#guard result source moved .typeMatches 11 == .ok (1, 1, true, false)
#guard result moved source .typeMatches 11 3 == .ok (1, 0, true, false)
#guard result source wider .typeSize == .error .badAccess
#guard result source absent .typeSize 11 == .ok (4, 0, true, false)
#guard result source absent .typeIdTarget 11 == .ok (2, 0, false, false)
#guard result source absent .fieldExists == .ok (1, 0, true, false)
#guard result source absent .fieldByteSize == .ok (4, 0, true, true)
#guard result source wider .fieldByteSize 999 == .error .badString
#guard result source wider .typeExists 11 999 == .error .badType

/- The target bitfield crosses an 8-bit boundary. An aligned 16-bit load suffices. -/
def bf (enc off bits : Nat) : Graph :=
  ⟨[⟨33, .int 1 enc 0 8⟩, ⟨1, .struct_ 16 true [⟨3, 1, off, bits⟩]⟩], names⟩

def bfQuery (k : CoreKind) (order : ISA.Endian := .little) :=
  result (bf 0 1 3) (bf 1 22 6) k 5 2 { endian := order }

#guard bfQuery .fieldByteOffset == .ok (0, 2, false, false)
#guard bfQuery .fieldByteSize == .ok (1, 2, false, false)
#guard bfQuery .fieldSigned == .ok (0, 1, true, false)
#guard bfQuery .fieldLshiftU64 == .ok (60, 52, false, false)
#guard bfQuery .fieldLshiftU64 .big == .ok (57, 54, false, false)
#guard bfQuery .fieldRshiftU64 == .ok (61, 58, true, false)
#guard bitWindow 63 2 1 == .error .badBitfield

/- Enum lookup follows names across changed indices and representations. -/
def smallEnum : Graph := ⟨[⟨21, .enum_ 4 true [⟨23, 0xffffffff⟩]⟩], names⟩
def bigEnum : Graph :=
  ⟨[⟨21, .enum64 8 false [⟨31, 2⟩, ⟨25, 0x1234567887654321⟩]⟩], names⟩
def wide : List Slot := [⟨0x18, 2, 0, 0, -1⟩, ⟨0, 0, 0, 0, -1⟩]
def enumRelo : CoreRelo := ⟨0, 1, 11, .enumvalValue⟩

#guard result smallEnum bigEnum .enumvalExists 11 1 == .ok (1, 1, true, false)
#guard result smallEnum absent .enumvalExists 11 1 == .ok (1, 0, true, false)
#guard result smallEnum bigEnum .enumvalValue 5 1 == .error .badAccess

example : relocate smallEnum bigEnum {} { code := wide } enumRelo =
    .ok ⟨[⟨0x18, 2, 0, 0, 0x87654321⟩, ⟨0, 0, 0, 0, 0x12345678⟩], [(1, [1])]⟩ := by
  cbv

example : relocate smallEnum absent {} { code := wide } enumRelo =
    .ok ⟨[poisoned, poisoned], [(1, [])]⟩ := by cbv

/- Local anonymous member disappears. Target crosses a different anonymous union.
Both root stride and array stride change. The final target array is flexible. -/
def nested : Graph :=
  ⟨[uint 4, ⟨0, .array 1 1 3⟩,
    ⟨0, .struct_ 12 false [⟨3, 2, 0, 0⟩]⟩,
    ⟨1, .struct_ 16 false [⟨0, 3, 32, 0⟩]⟩], names ++ bytes "1:0:0:2" ++ [0]⟩

def flex (count : Nat) : Graph :=
  ⟨[uint 8, ⟨0, .array 1 1 count⟩, ⟨0, .const 2⟩,
    ⟨0, .union_ 16 false [⟨19, 1, 0, 0⟩, ⟨3, 3, 0, 0⟩]⟩,
    ⟨13, .struct_ 24 false [⟨19, 1, 0, 0⟩, ⟨0, 4, 64, 0⟩]⟩], names⟩

#guard result nested (flex 0) .fieldByteOffset names.length 4 == .ok (28, 48, true, false)
#guard result nested (flex 2) .fieldExists names.length 4 == .ok (1, 0, true, false)
#guard result nested (flex 0) .fieldSigned names.length 4 == .error .unsupportedAccess
#guard localField nested 8 4 [0, 0, 0, 3] == .error .badAccess
#guard localField nested 8 4 [0, 2] == .error .badAccess
#guard strip ⟨[⟨1, .typedef 1⟩], names⟩ 1 == .error .badType

/- Additional structural matching rules. -/
def sig (t : Kind) : Graph :=
  ⟨[⟨1, t⟩, ⟨0, .ptr 1⟩, ⟨0, .funcProto 0 [⟨3, 2⟩]⟩, ⟨19, .typedef 3⟩], names⟩

#guard result (sig (.struct_ 8 false [⟨3, 2, 0, 0⟩])) (sig (.fwd false))
  .typeMatches 11 4 == .ok (1, 1, true, false)
#guard result (sig (.struct_ 8 false [])) (sig (.fwd true))
  .typeMatches 11 4 == .ok (1, 0, true, false)
#guard result smallEnum ⟨[⟨21, .enum64 4 false [⟨25, 9⟩]⟩], names⟩
  .typeMatches 11 1 == .ok (1, 1, true, false)
#guard result nested nested .typeExists 11 3 == .error .anonymousRoot
#guard result nested absent .typeIdLocal 11 3 == .ok (3, 3, false, false)

/- Multiple hits with equal offsets and differing widths keep the first width.
For existence, unequal *bit* offsets are ambiguous even if both return 1. -/
def extra (g : Graph) (name typeId bitOff : Nat) : Graph :=
  { g with types := g.types ++ [⟨1, .struct_ 24 false [⟨name, typeId, bitOff, 0⟩]⟩] }

#guard (resolve source (extra wider 3 2 64) {} offsetRelo).map
  (fun res => (res.candidates, res.decision.target.size)) == .ok ([3, 4], 8)
#guard result source (extra wider 3 2 64) .fieldByteSize == .error .ambiguousValue
#guard result source (extra wider 3 2 32) .fieldExists == .error .ambiguousOffset
#guard result source (extra wider 19 1 64) .typeIdTarget 11 == .error .ambiguousValue

def mov (n : Nat) : Slot := ⟨0xb7, 1, 0, 0, BitVec.ofNat 32 n⟩

/- A total miss leaves the pool intact. Next, x narrows it to ID 3.
Only then is the target ID query unambiguous. Other sections are skipped. -/
def sequence : Ext :=
  ⟨[], [], [⟨9, [⟨0, 2, 11, .typeMatches⟩]⟩, ⟨3, [⟨99, 2, 5, .fieldExists⟩]⟩,
            ⟨9, [⟨8, 2, 5, .fieldByteOffset⟩, ⟨16, 2, 11, .typeIdTarget⟩]⟩]⟩

#guard relocateSection source (extra wider 19 1 64) {} sequence [112]
    [mov 1, load 1 2, mov 999] == .ok ⟨[mov 0, ⟨0x79, 1, 2, 8, 0⟩, mov 3], [(2, [3])]⟩

/- Resize eligibility, form, width, range and original checks. -/
def signedWide : Graph :=
  { wider with types := wider.types.set 0 ⟨33, .int 8 1 0 64⟩ }

def single (dst : Graph) (s : Slot) :=
  (relocate source dst {} { code := [s] } offsetRelo).map State.code

#guard single signedWide (load 1 2) == .ok [poisoned]
#guard single signedWide (mov 0) == .ok [mov 8]
#guard single wider ⟨0x62, 1, 0, 0, 7⟩ == .ok [⟨0x7a, 1, 0, 8, 7⟩]
#guard single wider ⟨0x63, 1, 2, 0, 0⟩ == .ok [⟨0x7b, 1, 2, 8, 0⟩]
#guard single wider ⟨0x69, 1, 2, 0, 0⟩ == .error .wrongWidth
#guard single wider ⟨0x61, 1, 2, 4, 0⟩ == .error .wrongOriginal
#guard single (destination 32768 8) (load 1 2) == .error .outOfRange
#guard single wider (mov 1) == .error .wrongOriginal
#guard single wider ⟨0x04, 1, 0, 0, 0⟩ == .ok [⟨0x04, 1, 0, 0, 8⟩]
#guard single wider ⟨0xbf, 1, 2, 0, 0⟩ == .error .badInsn
#guard single wider ⟨0x95, 0, 0, 0, 0⟩ == .error .badInsn
#guard single absent (mov 123) == .ok [poisoned]

def pointers : Graph :=
  ⟨[⟨0, .ptr 0⟩, ⟨1, .struct_ 8 false [⟨3, 1, 0, 0⟩]⟩], names⟩

#guard (relocate pointers pointers { target32 := true }
    { code := [⟨0x79, 1, 2, 0, 0⟩] } offsetRelo).map State.code == .ok [load 1 2]

def decision : Decision := ⟨{ val := 0 }, { val := 8 }, false⟩
#guard patchAt decision wide 0 == .error .wrongOriginal
#guard patchAt decision wide 1 == .error .badSite
#guard patchAt decision wide 8 == .error .badSite
#guard patchAt decision wide 16 == .error .badSite
#guard patchAt decision (wide.take 1) 0 == .error .badSite
#guard patchAt decision (wide.set 1 (mov 0)) 0 == .error .badInsn
#guard patchAt decision (wide.set 0 ⟨0x18, 2, 1, 0, 0⟩) 0 == .error .badInsn
#guard (relocate smallEnum bigEnum {} { code := [mov 0xffffffff] } enumRelo).map
  State.code == .ok [mov 0x87654321]

/- Decode and validate both BTF graphs and .BTF.ext, then patch and serialize
an actual eight-byte instruction. Byte order affects register packing too. -/
def wireLoad (order : ISA.Endian) (input : List ISA.Byte) : Option (List ISA.Byte) := do
  let e := if order == .little then BTF.Endian.le else .be
  let (_, src) ← BTF.parse { ptrBytes := 8 } (← BTF.encode e source)
  let (_, dst) ← BTF.parse { ptrBytes := 8 } (← BTF.encode e wider)
  let ext ← BTF.parseExt e src (← BTF.encodeExt e metadata)
  let slots ← ISA.Wire.read input
  let code := slots.map (ISA.Extended.Raw.unpack order)
  let out ← (relocateSection src dst { endian := order } ext [112] code).toOption
  return ISA.Wire.write (out.code.map (ISA.Extended.Raw.pack order))

#guard wireLoad .little [0x61, 0x21, 0, 0, 0, 0, 0, 0] ==
    some [0x79, 0x21, 8, 0, 0, 0, 0, 0]
#guard wireLoad .big [0x61, 0x12, 0, 0, 0, 0, 0, 0] ==
    some [0x79, 0x12, 0, 8, 0, 0, 0, 0]

end Silmaril.Machine.BPF.Core.Checks

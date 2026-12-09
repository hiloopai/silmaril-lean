module

import Silmaril.Machine.BPF.Portable.Thms
meta import Silmaril.Machine.BPF.Portable.Defs
import Silmaril.Machine.BPF.BTF.Defs
meta import Silmaril.Machine.BPF.BTF.Defs

/-! Offline vectors for the full section, VM and byte-layout boundaries. -/

namespace Silmaril.Machine.BPF.Portable.Checks
open Core.Layouts

def context (m : Extended.Memory) : Extended.World Unit := { memory := m, shared := () }

def input (order : ISA.Endian) (address count : Nat) (v : BitVec 32) :=
  context (place order Extended.Memory.empty address count v)

/-- Round-trip both graph blobs and the extension through the BTF validators.
The source and target contexts have different base addresses. -/
def trial (order : ISA.Endian) (n : Nat) (v : BitVec 32) :
    Option (Extended.Stop × Extended.Stop) := do
  let e := if order == .little then BTF.Endian.le else .be
  let (_, src) ← BTF.parse { ptrBytes := 8 } (← BTF.encode e source)
  let (_, dst) ← BTF.parse { ptrBytes := 8 } (← BTF.encode e (destination n 8))
  let ext ← BTF.parseExt e src (← BTF.encodeExt e metadata)
  let bs ← (relocateBytes src dst { endian := order } ext [112] (original order)).toOption
  let before ← (execute order (original order) (input order 512 4 v) 512).reason?
  let after ← (execute order bs (input order (1024 + n) 8 v) 1024).reason?
  return (before, after)

#guard trial .little 8 0xfedcba98 == some (.exit 0xfedcba98, .exit 0xfedcba98)
#guard trial .big 264 0xffffffff == some (.exit 0xffffffff, .exit 0xffffffff)
#guard trial .little 32760 0 == some (.exit 0, .exit 0)

#guard (move .little (destination 264 8)).toOption ==
  some [0x79, 0x10, 8, 1, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]
#guard (move .big (destination 264 8)).toOption ==
  some [0x79, 0x01, 1, 8, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]
#guard (move .little noField).toOption ==
  some [0x85, 0, 0, 0, 0x10, 0x23, 0xad, 0x0b, 0x95, 0, 0, 0, 0, 0, 0, 0]

/- The old program reads y in the new object. The relocated program reads x.
The bytes here are independent of the field constructor. -/
def object : Extended.World Unit :=
  context fun i => match ([3, 0, 0, 0, 0, 0, 0, 0,
      0x98, 0xba, 0xdc, 0xfe, 0, 0, 0, 0] : List ISA.Byte)[i]? with
    | some x => .ro x
    | none => .unmapped

#guard (execute .little (original .little) object 0).reason? == some (.exit 3)
#guard (execute .little (relocated .little 8) object 0).reason? == some (.exit 0xfedcba98)
#guard (execute .little (relocated .little 8) object 1).reason? ==
  some (.fault (.ub .misaligned))
#guard (execute .little (relocated .little 8) (input .little 8 4 99) 0).reason? ==
  some (.fault (.ub .unreadable))
#guard (execute .little (poisonCode .little) object 0).reason? ==
  some (.fault (.rejected .encoding))

def failure {α : Type} : Core.Result α → Option Core.Error
  | .error e => some e
  | .ok _ => none

#guard failure (move .little (destination 32768 8)) == some .outOfRange
#guard failure (relocateBytes source (destination 8 8) {} metadata [112]
    ((original .little).set 2 4)) == some .wrongOriginal
#guard failure (relocateBytes source (destination 8 8) {} metadata [112]
    ((original .little).take 15)) == some .badInsn

end Silmaril.Machine.BPF.Portable.Checks

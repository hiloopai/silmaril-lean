module

meta import Silmaril.Machine.X86.Paging.Codec.Defs
import Silmaril.Machine.X86.Paging.Thms
import Silmaril.Machine.X86.Paging.Codec.Thms

namespace Silmaril.Machine.X86.Paging.Codec

private def cpu : Profile := ⟨36, by decide, by decide, true, true⟩

private def error? (p : Profile) (n : Nat) (w : BitVec 64) : Option Reserved :=
  match decode p n w with
  | .error e => some e
  | .ok _ => none

private def page? (n : Nat) (w : BitVec 64) : Option (Size × Nat × Bool) :=
  match decode cpu n w with
  | .ok (.page e) => some (e.size, e.frame.base, e.attributes.pat)
  | _ => none

-- At PT bit 12 belongs to the frame. At PD/PDPT it is PAT when PS is set.
#guard page? 0 0x3081 == some (.k4, 0x3000, true)
#guard page? 1 0x201081 == some (.m2, 0x200000, true)
#guard page? 2 0x40000081 == some (.g1, 0x40000000, false)
#guard page? 2 0x40001081 == some (.g1, 0x40000000, true)
#guard page? 0 0xFFFFFFFFF == some (.k4, 0xFFFFFF000, true)
#guard page? 0 0x7FF0000000000001 == some (.k4, 0, false)
#guard error? cpu 0 0x1000000001 == some .physicalWidth
#guard error? cpu 1 0x2081 == some .padding
#guard error? cpu 2 0x20000081 == some .padding
#guard error? cpu 3 0x81 == some .upperPS
#guard error? cpu 4 0x81 == some .upperPS
#guard error? { cpu with page1G := false } 2 0x81 == some .unsupported1G
#guard error? { cpu with nxe := false } 3 0x8000000000000001 == some .xd
#guard error? { cpu with nxe := false } 4 0xFFFFFFFFFFFFFFFE == none

-- First words of the two high canonical halves.
example : indices .four 0xFFFF800000000000 ⟨3, by decide⟩ = 256 := by decide
example : indices .five 0xFF00000000000000 ⟨4, by decide⟩ = 256 := by decide

end Silmaril.Machine.X86.Paging.Codec

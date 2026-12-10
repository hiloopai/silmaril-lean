module

public import Silmaril.Machine.VirtualAddress.Defs
public import Silmaril.Machine.X86.Paging.Defs

@[expose] public section

namespace Silmaril.Machine.X86.Paging

def Mode.addressWidth : Mode → VirtualAddress.Width
  | .four => .w48
  | .five => .w57

/-- Definitionally Virt48 or Virt57, including both extreme words. -/
abbrev Mode.Input (m : Mode) := VirtualAddress.Address m.addressWidth .both .full

def Mode.digits (m : Mode) (v : m.Input) : Level m → Index :=
  indices m v.raw.toBitVec

/-- Reconstruct the unsigned 64-bit word, including its sign extension. -/
def Mode.pack (m : Mode) (ds : Level m → Index) (off : Fin 4096) : BitVec 64 :=
  let atDigit := fun i => if h : i < m.top + 1 then ds ⟨i, h⟩ else 0
  (BitVec.ofNat m.width (assemble atDigit off (m.top + 1))).signExtend 64

end Silmaril.Machine.X86.Paging

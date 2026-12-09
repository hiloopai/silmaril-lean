module

public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp

open Standard Object

def readName : Name := ⟨"X86ISA", "READ-*IP$INLINE"⟩

def n16 (x : Object) : Object := loghead (integer 16) x

def n32 (x : Object) : Object := loghead (integer 32) x

/-- The pinned pointer query returns RIP in mode 0, a CS.D-selected
low-bit projection in mode 1, and zero in every other case. -/
def read (mode state : Object) : Object :=
  let ip := Status.Rip.read state
  if mode.eql (integer 0) = nil then
    if mode.eql (integer 1) = nil then integer 0
    else
      let d := AddressSize.descriptorD (AddressSize.segmentAttribute (integer 1) state)
      if d.equal (integer 1) = nil then n16 ip else n32 ip
  else ip

end Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp

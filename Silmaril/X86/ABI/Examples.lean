module

import Silmaril.X86.ABI
public import Silmaril.X86.ABI.SysV.Examples.Thms
meta import Silmaril.X86.ABI.Defs

/-! The getting-started example uses the same byte query on two different register banks. -/

open Silmaril.X86.ABI

def buffer : ByteRange := ⟨100, 5, by decide⟩

namespace ReadExample

def args : Linux.Arguments Linux.Native.read :=
  Linux.decode Linux.Native.read ⟨0, fun i => [3, 100, 5][i.val]?.getD 0⟩

def capacity := Linux.Contract.bare.inputs Linux.Native.read {} args
  ⟨.operand 1, .write, .pointee⟩

#guard capacity.overlapsMem buffer == some true

end ReadExample

namespace PointerExample

def sig : SysV.Contract.Fixed := ⟨{ named := [.pointer], result := none }, rfl⟩
def args : SysV.Arguments sig.val := ⟨(100#64, ()), ()⟩
def policy : SysV.Contract.Policy := ⟨fun _ _ => True, fun _ => False⟩
def ctx : SysV.Contract.Context := ⟨0x1000, 0x2000, 1016, none⟩
def location (role : Role) := (SysV.Contract.fixed policy).inputs sig ctx args
  ⟨.named ⟨0, by decide⟩, .read, role⟩

#guard (location .address).registers.known.map (fun r => r.reg) == [.gp .rdi]
#guard (location .address).overlapsMem buffer == some false
#guard (location .pointee).overlapsMem buffer == none

end PointerExample

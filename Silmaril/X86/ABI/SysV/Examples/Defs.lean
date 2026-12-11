module

public import Silmaril.X86.ABI.SysV.Defs

/-! A call boundary that produces a 24-byte indirect result in write-only
storage. Only the return link has any initial backing bytes. -/

@[expose] public section
namespace Silmaril.X86.ABI.SysV.Examples.WriteOnly

open Silmaril.Machine.SystemV.Abi

def triple := Ty.struct (List.replicate 3 (.scalar (.integer .long .signed)))
def signature : Signature := { named := [], result := some triple }
def arguments : Arguments signature := ⟨(), ()⟩
def answer : ReturnValue signature :=
  ⟨(BitVec.ofNat 64 12, BitVec.ofNat 64 34, BitVec.ofNat 64 56, ())⟩

def bytes := Silmaril.Machine.LittleEndian.encodeWords [12, 34, 56]
def exitPC : Word := 0x400200
def link := Silmaril.Machine.LittleEndian.encodeWords [exitPC]

def initial : Ffi.State where
  machine :=
    { core := { regs := fun r => match r with | .rsp => 4088 | .rdi => 8192 | _ => 0
                rip := 0x400100, flags := ⟨none, none, none, none, none, none⟩ }
      memory := ⟨[⟨4088, 8, ⟨true, false, false⟩⟩, ⟨8192, 24, ⟨false, true, false⟩⟩],
        Silmaril.Process.Memory.install ∅ 4088 link⟩ }
  vectors := fun _ => 0
  x87 := fun _ => 0
  direction := false
  x87Mode := true
  mxcsr := 0
  x87Control := 0
  fsBase := 0

def invocation : Ffi.Call := ⟨0x400100, exitPC, initial, some 8192⟩
def unaliased (addr size : Nat) : Prop := addr = 8192 ∧ size = 24

def finish (c : Ffi.Call) (m : Silmaril.Process.Memory) : Ffi.State :=
  let core := c.initial.machine.core
  let regs := (core.write .rax (core.read .rdi)).write .rsp (core.read .rsp + 8)
  { c.initial with machine := ⟨{ regs with rip := c.exit }, m⟩ }

/-- One permission-checked write followed by the register updates at RET.
The link and its destination are checked by Entry. -/
def produce (c : Ffi.Call) : Option Ffi.State :=
  (c.initial.machine.memory.writeBytes (c.initial.machine.core.read .rdi).toNat bytes).map (finish c)

end Silmaril.X86.ABI.SysV.Examples.WriteOnly

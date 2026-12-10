module

import Silmaril.X86.ABI.Linux.Contract.Thms
meta import Silmaril.X86.ABI.Linux.Contract

open Silmaril.X86 Silmaril.X86.ABI.Linux Silmaril.X86.ABI.Linux.Contract

example (st : State) (x : Arguments Native.read)
    (h : selector .syscall st = none) : ¬ bare.pre Native.read st {} x := by
  intro hx
  have selected : selector .syscall st = some Native.read := ((bare_pre_iff _ _ _ _).mp hx).1
  simp [h] at selected

example (b a : MState) : ¬ full.Step I386.exit b a := by
  rintro ⟨_, r, _⟩
  exact exits_no_result rfl r.result

def x : Arguments I386.readv :=
  decode I386.readv ⟨145, fun i => [5,100,1][i.val]?.getD 0⟩

def y : ReturnValue I386.readv := ⟨2, rfl⟩

def core : State := ⟨fun _ => 0, 0, ⟨none,none,none,none,none,none⟩, 0⟩

def before : MState :=
  ⟨install .int80 (encode x) core,
    ⟨[⟨100,8,⟨true,false,false⟩⟩, ⟨200,4,⟨false,true,false⟩⟩],
     Silmaril.Process.Memory.install {} 100 [200,0,0,0,4,0,0,0]⟩⟩

def after : MState :=
  ⟨core.write .rax (encodeReturn y), ⟨[], Silmaril.Process.Memory.install {} 200 [65,66]⟩⟩

def pre := x.pre (.ofMemory before.memory .read)
def post := x.post y (.ofMemory before.memory .read) (.written before.memory after.memory)

theorem sample : full.Holds I386.readv before {} pre after post := by
  apply lift_holds
  exact bare_install (select_mem (by decide +kernel : select .int80 145 = some I386.readv))
    core core {} x y

example (other : Postcondition I386.readv) (h : other ≠ post) :
    ¬ full.Holds I386.readv before {} pre after other :=
  fun held => h (full_unique held sample).2

def readTable : ABI.Query Location := ⟨.operand 1, .read, .pointee⟩
def readBuffer : ABI.Query Location := ⟨.operand 1, .write, .pointee⟩

def mem (f : ABI.Footprint width) : List (Nat × Nat) × Bool :=
  (f.memory.known.map (fun r => (r.base, r.size)), f.memory.complete)

def regs (f : ABI.Footprint width) : List (Reg × Nat × Nat) × Bool :=
  (f.registers.known.map (fun r => (r.reg, r.bits.base, r.bits.size)), f.registers.complete)

-- With no snapshot the table address is known but its targets are unresolved.
#guard mem (bare.inputs I386.readv {} x readTable) == ([(100,8)],false)
#guard mem (bare.outputs I386.readv {} x y readBuffer) == ([],false)
#guard mem (full.inputs I386.readv {} pre readTable) == ([(100,8)],true)
#guard mem (full.inputs I386.readv {} pre readBuffer) == ([(200,4)],true)
#guard mem (full.outputs I386.readv {} pre post readBuffer) == ([(200,2)],true)
#guard mem (full.outputs I386.readv {} pre post ⟨.operand 0,.write,.pointee⟩) == ([],true)
#guard (post.objects.writes.head?.bind fun a => a.after.map Subtype.val) == some [65,66]

def target : ABI.ByteRange := ⟨200, 1, by decide⟩

#guard (bare.inputs I386.readv {} x readBuffer).overlapsMem target == none
#guard (full.inputs I386.readv {} pre readBuffer).overlapsMem target == some true
#guard (full.inputs I386.readv {} pre readTable).overlapsMem target == some false
#guard (selector .syscall (core.write .rax 0x40000203)).map Signature.name == some "readv"

-- Direction, storage cell, role and low-bit width are independently queryable.
#guard regs (full.inputs I386.readv {} pre ⟨.operand 1,.read,.address⟩) == ([(Reg.rcx,0,32)],true)
#guard regs (bare.inputs I386.readv {} x ⟨.selector,.read,.value⟩) == ([(Reg.rax,0,32)],true)
#guard regs (bare.outputs I386.readv {} x y ⟨.clobber .rcx,.write,.value⟩) == ([],true)
#guard regs (full.outputs I386.readv {} pre post ⟨.result,.write,.value⟩) == ([(Reg.rax,0,32)],true)

def emptyArgs (s : Signature) : Arguments s := decode s ⟨0,fun _ => 0⟩

#guard regs (bare.inputs Native.openat {} (emptyArgs _) ⟨.operand 3,.read,.value⟩) ==
  ([(Reg.r10,0,16)],true)
#guard regs (bare.inputs Native.openat {} (emptyArgs _) ⟨.operand 4,.read,.value⟩) == ([],true)
#guard regs (bare.outputs X32.read {} (emptyArgs _) ⟨0,rfl⟩ ⟨.clobber .r11,.write,.value⟩) ==
  ([(Reg.r11,0,64)],true)
#guard regs (bare.outputs Native.mmap {} (emptyArgs _) ⟨4096,rfl⟩ ⟨.result,.write,.address⟩) ==
  ([(Reg.rax,0,64)],true)
#guard regs (bare.outputs Native.mmap {} (emptyArgs _) ⟨-12,rfl⟩ ⟨.result,.write,.address⟩) ==
  ([],true)
#guard mem (bare.inputs Native.ioctl {} (emptyArgs _) ⟨.operand 2,.write,.pointee⟩) == ([],false)

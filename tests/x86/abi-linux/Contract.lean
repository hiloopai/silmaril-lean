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

namespace OverwrittenLength

-- The payload at 100 changes the entry capacity from 0 to 16 before
-- move_addr_to_user reads it. The peer address is a separate output.
def operands : Arguments Native.recvfrom :=
  decode Native.recvfrom ⟨45, fun i => [5,100,4,0,200,100][i.val]?.getD 0⟩

def result : ReturnValue Native.recvfrom := ⟨4,rfl⟩

def start : MState :=
  ⟨install .syscall (encode operands) core,
    ⟨[⟨100,4,⟨true,true,false⟩⟩, ⟨200,16,⟨true,true,false⟩⟩],
      Silmaril.Process.Memory.install
        (Silmaril.Process.Memory.install {} 100 [0,0,0,0]) 200 (List.replicate 16 0)⟩⟩

def finish : MState :=
  let mem := Silmaril.Process.Memory.install start.memory.bytes 100 [16,0,0,0]
  let mem := Silmaril.Process.Memory.install mem 200 (2 :: List.replicate 15 0)
  ⟨core.write .rax (encodeReturn result), { start.memory with bytes := mem }⟩

def input := operands.pre (.ofMemory start.memory .read)
def output := operands.post result (.ofMemory start.memory .read) (.written start.memory finish.memory)

example : full.Holds Native.recvfrom start {} input finish output := by
  apply lift_holds
  exact bare_install (select_mem (by decide +kernel : select .syscall 45 = some Native.recvfrom))
    core core {} operands result

def peer : ABI.Query Location := ⟨.operand 4,.write,.pointee⟩
def answer := full.outputs Native.recvfrom {} input output peer

#guard start.memory.readBytes 200 1 != finish.memory.readBytes 200 1
#guard (full.inputs Native.recvfrom {} input peer).overlapsMem target == none
#guard mem answer == ([(200,16)],false)
#guard answer.overlapsMem target == some true
#guard (output.objects.issues.map Obligation.reason).contains .metadataOverlap

end OverwrittenLength

namespace ShortBatch

-- Both datagrams write payloads. The second header is readable but the
-- store to its msg_len cannot succeed. Only the first message is counted.
def operands : Arguments I386.recvmmsg :=
  decode I386.recvmmsg ⟨337, fun i => [5,100,2,0,0][i.val]?.getD 0⟩

def result : ReturnValue I386.recvmmsg := ⟨1,rfl⟩

def header (p : Silmaril.Process.Byte) : Bytes :=
  List.replicate 8 0 ++ [p,0,0,0,1,0,0,0] ++ List.replicate 16 0

def start : MState :=
  let mem := Silmaril.Process.Memory.install {} 100 (header 176 ++ header 184)
  let mem := Silmaril.Process.Memory.install mem 176 [192,0,0,0,4,0,0,0,200,0,0,0,4,0,0,0]
  let mem := Silmaril.Process.Memory.install mem 192 (List.replicate 12 0)
  ⟨install .int80 (encode operands) core,
    ⟨[⟨100,60,⟨true,true,false⟩⟩, ⟨160,32,⟨true,false,false⟩⟩,
      ⟨192,12,⟨true,true,false⟩⟩], mem⟩⟩

def finish : MState :=
  let mem := Silmaril.Process.Memory.install start.memory.bytes 128 [1,0,0,0]
  let mem := Silmaril.Process.Memory.install mem 192 [65]
  let mem := Silmaril.Process.Memory.install mem 200 [66,67]
  ⟨core.write .rax (encodeReturn result), { start.memory with bytes := mem }⟩

def input := operands.pre (.ofMemory start.memory .read)
def output := operands.post result (.ofMemory start.memory .read) (.written start.memory finish.memory)

example : full.Holds I386.recvmmsg start {} input finish output := by
  apply lift_holds
  exact bare_install (select_mem (by decide +kernel : select .int80 337 = some I386.recvmmsg))
    core core {} operands result

def answer := full.outputs I386.recvmmsg {} input output readBuffer

#guard !(start.memory.checkSpan .write 160 4)
#guard start.memory.readBytes 200 1 != finish.memory.readBytes 200 1
#guard mem answer == ([(100,32),(192,1),(132,32),(200,4)],false)
#guard answer.overlapsMem target == some true
#guard (output.objects.issues.map Obligation.reason).contains (.possibleAttempt 1)

end ShortBatch

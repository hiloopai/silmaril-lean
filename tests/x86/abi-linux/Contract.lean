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

-- The payload at 0x20000 changes the entry capacity from 0 to 16 before
-- move_addr_to_user reads it. The peer address is a separate output.
def operands : Arguments Native.recvfrom :=
  decode Native.recvfrom ⟨45, fun i => [5,0x20000,4,0,0x30000,0x20000][i.val]?.getD 0⟩

def result : ReturnValue Native.recvfrom := ⟨4,rfl⟩

def start : MState :=
  ⟨install .syscall (encode operands) core,
    ⟨[⟨0x20000,4,⟨true,true,false⟩⟩, ⟨0x30000,16,⟨true,true,false⟩⟩],
      Silmaril.Process.Memory.install
        (Silmaril.Process.Memory.install {} 0x20000 [0,0,0,0]) 0x30000 (List.replicate 16 0)⟩⟩

def finish : MState :=
  let mem := Silmaril.Process.Memory.install start.memory.bytes 0x20000 [16,0,0,0]
  let mem := Silmaril.Process.Memory.install mem 0x30000 ([2,0,4,0,127,0,0,1] ++ List.replicate 8 0)
  ⟨core.write .rax (encodeReturn result), { start.memory with bytes := mem }⟩

def input := operands.pre (.ofMemory start.memory .read)
def output := operands.post result (.ofMemory start.memory .read) (.written start.memory finish.memory)

example : full.Holds Native.recvfrom start {} input finish output := by
  apply lift_holds
  exact bare_install (select_mem (by decide +kernel : select .syscall 45 = some Native.recvfrom))
    core core {} operands result

def target : ABI.ByteRange := ⟨0x30000,16,by decide⟩
def peer : ABI.Query Location := ⟨.operand 4,.write,.pointee⟩
def answer := full.outputs Native.recvfrom {} input output peer

#guard start.memory.readBytes 0x30000 1 != finish.memory.readBytes 0x30000 1
#guard (full.inputs Native.recvfrom {} input peer).overlapsMem target == none
#guard mem answer == ([(0x30000,16)],false)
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

namespace NativeBatch

-- The second 64-byte mmsghdr straddles a page boundary. Only its
-- trailing msg_len and padding fall in the read-only page.
def vec := 0x20f88
def le64 (n : Nat) : Bytes :=
  (List.range 8).map fun i => BitVec.ofNat 8 (n >>> (8*i))

def header (ptr : Nat) : Bytes := [0,0,ptr,1,0,0,0,0].flatMap le64

def entryMemory : Silmaril.Process.Memory :=
  let mem := Silmaril.Process.Memory.install {} vec (header 0x30000 ++ header 0x30010)
  let mem := Silmaril.Process.Memory.install mem 0x30000 ([0x40000,4,0x50000,4].flatMap le64)
  let mem := Silmaril.Process.Memory.install mem 0x40000 [0,0,0,0]
  let mem := Silmaril.Process.Memory.install mem 0x50000 [0,0,0,0]
  ⟨[⟨0x20000,4096,⟨true,true,false⟩⟩, ⟨0x21000,4096,⟨true,false,false⟩⟩,
    ⟨0x30000,32,⟨true,false,false⟩⟩, ⟨0x40000,4,⟨true,true,false⟩⟩,
    ⟨0x50000,4,⟨true,true,false⟩⟩], mem⟩

def operands (s : Signature) : Arguments s :=
  decode s ⟨s.eax.setWidth 64, fun i => [5,0x20f88,2,0,0][i.val]?.getD 0⟩

def start (s : Signature) : MState :=
  ⟨install s.mode.entry (encode (operands s)) core, entryMemory⟩

def finish (receive : Bool) : MState :=
  let mem := Silmaril.Process.Memory.install entryMemory.bytes (vec + 56) [4,0,0,0]
  let mem := if receive then Silmaril.Process.Memory.install
      (Silmaril.Process.Memory.install mem 0x40000 [1,2,3,4]) 0x50000 [5,6]
    else mem
  ⟨core.write .rax 1, { entryMemory with bytes := mem }⟩

def input (s : Signature) := (operands s).pre (.ofMemory entryMemory .read)
def output {s : Signature} (r : ReturnValue s) (receive : Bool) :=
  (operands s).post r (.ofMemory entryMemory .read) (.written entryMemory (finish receive).memory)

def received := output (s := Native.recvmmsg) ⟨1,rfl⟩ true
def sent := output (s := Native.sendmmsg) ⟨1,rfl⟩ false

example : full.Holds Native.recvmmsg (start Native.recvmmsg) {} (input _) (finish true) received := by
  apply lift_holds
  exact bare_install (select_mem (by decide +kernel : select .syscall 299 = some Native.recvmmsg))
    core core {} (operands _) ⟨1,rfl⟩

example : full.Holds Native.sendmmsg (start Native.sendmmsg) {} (input _) (finish false) sent := by
  apply lift_holds
  exact bare_install (select_mem (by decide +kernel : select .syscall 307 = some Native.sendmmsg))
    core core {} (operands _) ⟨1,rfl⟩

def payload : ABI.ByteRange := ⟨0x50000,4,by decide⟩
def recvWrites := full.outputs Native.recvmmsg {} (input _) received readBuffer
def sendReads := full.outputs Native.sendmmsg {} (input _) sent readTable

#guard vec + 64 + 56 == 0x21000
#guard entryMemory.checkSpan .write (vec + 64) 56 && !entryMemory.checkSpan .write 0x21000 4
#guard entryMemory.readBytes 0x50000 2 != (finish true).memory.readBytes 0x50000 2
#guard mem recvWrites == ([(vec,64),(0x40000,4),(vec+64,64),(0x50000,4)],false)
#guard recvWrites.overlapsMem payload == some true
#guard sendReads.overlapsMem payload == some true && !sendReads.memory.complete
#guard (received.objects.issues.map Obligation.reason).contains (.possibleAttempt 1)
#guard (sent.objects.issues.map Obligation.reason).contains (.possibleAttempt 1)

end NativeBatch

namespace ShadowStack

def operands : Arguments Native.map_shadow_stack :=
  decode Native.map_shadow_stack ⟨453, fun i => [0,24,1][i.val]?.getD 0⟩

def result : ReturnValue Native.map_shadow_stack := ⟨0x100000000,rfl⟩

def start : MState := ⟨install .syscall (encode operands) core, ⟨[],{}⟩⟩

def finish : MState :=
  ⟨core.write .rax (encodeReturn result),
    ⟨[⟨0x100000000,4096,⟨true,false,false⟩⟩],
      Silmaril.Process.Memory.install {} 0x100000010 (NativeBatch.le64 0x100000019)⟩⟩

def input := operands.pre (.ofMemory start.memory .read)
def output := operands.post result (.ofMemory start.memory .read) (.written start.memory finish.memory)

example : full.Holds Native.map_shadow_stack start {} input finish output := by
  apply lift_holds
  exact bare_install (select_mem (by decide +kernel : select .syscall 453 = some Native.map_shadow_stack))
    core core {} operands result

def token : ABI.Query Location := ⟨.result,.write,.pointee⟩

#guard mem (full.inputs Native.map_shadow_stack {} input token) == ([],false)
#guard mem (full.outputs Native.map_shadow_stack {} input output token) == ([(0x100000010,8)],true)
#guard mem (bare.outputs Native.map_shadow_stack {} operands result token) == ([(0x100000010,8)],true)
#guard output.objects.writes.any (fun a => a.layout == .shadowToken 0x100000019 && a.after.isNone)
#guard finish.memory.readBytes 0x100000010 8 == some (NativeBatch.le64 0x100000019)

end ShadowStack

namespace Framing

-- The earlier readv observation changes the mapping list. Hiding the
-- trees admits this state pair, while a frame would freeze the mappings.
example : full.Step I386.readv before after ∧ ¬ LogicalFrame post.objects before.memory after.memory := by
  refine ⟨⟨pre, post, {}, sample⟩, ?_⟩
  intro h
  cases h.2.1

def readArgs : Arguments Native.read := decode Native.read ⟨0,fun i => [3,200,4][i.val]?.getD 0⟩
def tree := (readArgs.post ⟨2,rfl⟩).objects
def changed : ABI.ByteRange := ⟨200,2,by decide⟩
def tailBytes : ABI.ByteRange := ⟨202,2,by decide⟩

#guard writeOverlap tree changed == some true
#guard writeOverlap tree tailBytes == some false
#guard writeOverlap ShortBatch.output.objects tailBytes == some true
#guard writeOverlap ShortBatch.output.objects ⟨500,1,by decide⟩ == none

def buffer : Area .native :=
  ⟨1,.output,.array "char __user *" 1,⟨200,2,by decide,by decide⟩,none,none⟩

theorem shortTree : tree = [.object buffer []] := by rfl

theorem locations : logicalWrites tree = .exact [changed] := by
  simp only [shortTree, logicalWrites, ABI.Linux.Footprint.writes, ABI.Linux.Footprint.issues,
    List.flatMap_cons, List.flatMap_nil, Effect.areas, Effect.issues, List.append_nil]
  rw [WellFounded.fix_eq, WellFounded.fix_eq]
  rfl

-- Discharge the extra frame assumption from a separate modeled store.
example (b a : Silmaril.Process.Memory) (h : b.writeBytes 200 [65,66] = some a) :
    a.readBytes 202 2 = b.readBytes 202 2 := by
  have frame : LogicalFrame tree b a := frame_of_writeBytes (span := changed)
    (by rw [locations]; rfl) (by rw [locations]; exact List.mem_singleton_self _) (by decide) h
  exact frame_readWith frame (probe := tailBytes) (by rw [writeOverlap, locations]; decide +kernel) .read

end Framing

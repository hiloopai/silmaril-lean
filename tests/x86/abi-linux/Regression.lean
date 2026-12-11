module

import Silmaril.X86.ABI.Linux.Thms
meta import Silmaril.X86.ABI.Linux.Defs

open Silmaril.X86 Silmaril.X86.ABI.Linux

example (a : Arguments Native.openat) : BitVec 16 := a.named "mode"
example (a : Arguments I386.pread64) : BitVec 32 := a.named "poshi"
example (a : Arguments X32.preadv) : BitVec 64 := a.get 3
example (a : Arguments Native.read) : dispatch .syscall (encode a) = .known Native.read a :=
  dispatch_encode a (by decide +kernel)
example (r : ReturnValue I386.exit_group) : False := exits_no_result rfl r
example : select .int80 222 = none := by decide +kernel
example : select .syscall 337 = none := by decide +kernel
example : select .syscall 0x40000013 = none := by decide +kernel
example : (select .syscall 0x40000203).map Signature.number = some 515 := by decide +kernel
example : errno? 0xfffff001#32 = some 4095 := by decide +kernel
example : errno? 0xfffff000#32 = none := by decide +kernel

def packet (ax : Word) (xs : List Word) : RawEntry :=
  ⟨ax, fun i => xs[i.val]?.getD 0⟩

def args (s : Signature) (xs : List Word) : Arguments s :=
  decode s (packet (s.eax.setWidth 64) xs)

def spans {m : Mode} (xs : List (Area m)) : List (Nat × Nat) :=
  xs.map fun a => (a.span.base, a.span.size)

def reasons {m : Mode} (f : Footprint m) : List Reason := f.issues.map Obligation.reason

def le (n w : Nat) : Bytes :=
  (List.range w).map fun i => BitVec.ofNat 8 (n >>> (8*i))

def blocks (xs : List (Nat × Bytes)) : Snapshot :=
  fun p n => xs.findSome? fun (base, bs) => Snapshot.ofBytes base bs p n

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

def completed {s : Signature} (a : Arguments s) (rax : Word)
    (before after : Snapshot := .empty) : IO (Footprint s.mode) := do
  let some r := decodeReturn s rax | throw (IO.userError ("cannot resume " ++ s.name))
  return (a.post r before after).objects

def registerTests : IO Unit := do
  let p := packet 0x1234567800000101 [0xffffffffffffffff, 100, 0, 0xff1234, 55, 66]
  let a := decode Native.openat p
  check "signed dfd and truncated mode" (a.integer 0 == -1 && a.nat 3 == 0x1234)
  check "zero-extension and unused slot" ((encode a).slots 0 == 0xffffffff && (encode a).slots 5 == 0)
  check "selector ignores high RAX" ((dispatch .syscall p).packet.2.rax == 257)
  check "native fourth argument" (decide (Native.openat.inputs.getLast? = some (Reg.r10, 16)))
  check "native clobbers" (decide (Native.read.outputs = [(.rax,64), (.rcx,64), (.r11,64)]))
  check "i386 registers" (decide (I386.read.inputs = [(.rax,32), (.rbx,32), (.rcx,32), (.rdx,32)]))
  check "i386 mmap is packed" (I386.mmap.prototype.fields.length == 1)
  check "i386 mmap2" (I386.mmap2.prototype.fields.length == 6)
  check "compat errno" ((decodeReturn I386.read 0x12345678fffffff2).bind (fun r => errno? r.raw) == some 14)
  check "native high successful address" ((decodeReturn Native.mmap 0xfffff001).isSome)
  check "no exit reply" (decodeReturn Native.exit 0).isNone
  check "exec only resumes on failure"
    ((decodeReturn Native.execve 0).isNone && (decodeReturn Native.execve (-2)).isSome)
  check "context restore" (decodeReturn X32.rt_sigreturn 0).isNone
  check "reserved and stub rows" (Native.uselib.availability == .reserved &&
    I386.uselib.availability == .stub && I386.vm86.availability == .stub)
  let hole := packet 0xdeadbeefffffffff [42]
  let req := dispatch .syscall hole
  check "unknown raw preserved" (req.packet.2.rax == hole.rax && req.packet.2.slots 0 == 42)
  check "unknown footprint" (reasons req.ranges == [.unknownSelector 0xffffffff])

def memoryTests : IO Unit := do
  let a := args Native.read [3, 100, 5]
  check "read capacity" (spans a.pre.objects.writes == [(100,5)] && a.pre.objects.reads.isEmpty)
  let mem : Silmaril.Process.Memory := ⟨[⟨100, 5, ⟨false,true,false⟩⟩], {}⟩
  let out : Silmaril.Process.Memory := ⟨[], Silmaril.Process.Memory.install {} 100 [65,66]⟩
  let post := Snapshot.written mem out
  check "entry write permission" ((Snapshot.written out out 100 2).isNone)
  check "entry read permission" ((Snapshot.ofMemory mem .read 100 2).isNone)
  let req := dispatchWith .syscall (encode a)
  let some reply := req.replyWith? 2 .empty post | throw (IO.userError "dispatch read")
  let done := req.replyObjects reply
  check "read short result and bytes" (spans done.writes == [(100,2)] &&
    (done.writes.head?.bind fun area => area.after.map Subtype.val) == some [65,66])
  let failure ← completed a (-14)
  check "error is not a count" (reasons failure == [.partialOnError] &&
    spans failure.writes == [(100,5)])
  let eof ← completed a 0
  check "EOF" eof.isEmpty
  let write := args Native.write [1, 100, 2]
  let w ← completed write 1 post
  check "write input prefix" (spans w.reads == [(100,1)] && w.writes.isEmpty &&
    (w.reads.head?.bind fun area => area.before.map Subtype.val) == some [65])
  let path := args Native.openat [-100, 100, 0, 0]
  check "missing path" (reasons path.pre.objects == [.missingInput])
  let text := Snapshot.ofBytes 100 [65,66,0,67]
  check "first terminator included" (spans (path.pre text).objects.reads == [(100,3)])
  check "bounded scan" (reasons (path.pre text {string := 2}).objects == [.terminator])
  check "short snapshot rejected" ((Snapshot.ofBytes 100 [1] 100 2).isNone)
  check "required null" (reasons (args Native.read [0,0,1]).pre.objects == [.nullPointer])
  check "empty span at null" (args Native.read [0,0,0]).pre.objects.isEmpty
  check "signed negative extent"
    (reasons (args Native.epoll_wait [0,100,-1]).pre.objects == [.negativeSize])
  check "compat overflow" (reasons (args I386.read [0,0xffffffff,2]).pre.objects == [.overflow])
  check "x32 high pointer" (reasons (args X32.read [0,0x100000000,1]).pre.objects == [.overflow])
  check "ioctl command remains symbolic"
    (reasons (args Native.ioctl [5,123,100]).pre.objects == [.command "ioctl" 123])
  let map := args Native.mmap [0,6000,3,0x22,-1,0]
  check "mmap flags" (Silmaril.Machine.Abi.Linux.Mmap.encode (mmapFlags map) == 0x22)
  check "mmap hint is not the answer" (reasons map.pre.objects == [.resultNeeded])
  let mapped ← completed map 0x20000
  check "mmap requested bytes, no user copy" (mapped.reads.isEmpty && mapped.writes.isEmpty &&
    mapped.mappings.map (fun (_, r) => (r.base,r.size)) == [(0x20000,6000)])
  let packed := Snapshot.ofBytes 100 ([0,4096,3,0x22,0xffffffff,0].flatMap (le · 4))
  let compat ← completed (args I386.mmap [100]) 0x40000 packed
  check "old mmap" (spans compat.reads == [(100,24)] &&
    compat.mappings.map (fun (_, r) => (r.base,r.size)) == [(0x40000,4096)])

def nestedTests : IO Unit := do
  for s in [Native.readv, I386.readv, X32.readv] do
    let w := s.mode.pointerBytes
    let a := args s [5, 100, 3]
    let table := Snapshot.ofBytes 100 ([200,2,500,0,300,4].flatMap (le · w))
    check "unresolved iovec children" (reasons a.pre.objects == [.missingInput])
    check "bounded vector traversal" (reasons (a.pre table {elements := 1}).objects == [.traversalLimit])
    let v ← completed a 5 table
    check "vector table" (spans v.reads == [(100, 6*w)])
    check "short scatter" (spans v.writes == [(200,2),(300,3)] && v.issues.isEmpty)
  let argv := blocks [(100,[65,0]), (200,le 100 4 ++ le 0 4)]
  let exec := (args X32.execve [100,200,0]).pre argv
  check "null-terminated argv" (spans exec.objects.reads == [(100,2),(200,4),(100,2),(204,4)])
  let recv := args Native.recvfrom [5,100,10,0,200,300]
  let net ← completed recv 3 (Snapshot.ofBytes 300 (le 16 4)) (Snapshot.ofBytes 300 (le 32 4))
  check "socklen capacity" (spans net.reads == [(300,4)] && spans net.writes == [(100,3),(300,4),(200,16)])
  let msg := blocks [(100, [0,0,200,1,0,0,0].flatMap (le · 4)), (200,le 300 4 ++ le 5 4)]
  let nested ← completed (args X32.recvmsg [3,100,0]) 2 msg
  check "msghdr -> iovec -> bytes" (spans nested.reads == [(100,28),(200,8)] &&
    spans nested.writes == [(100,28),(300,2)] && nested.issues.isEmpty)
  let mmsg := blocks [(100, [0,0,200,1,0,0,0,0].flatMap (le · 4)), (200,le 300 4 ++ le 5 4)]
  let after := Snapshot.ofBytes 100 ([0,0,999,1,0,0,0,3].flatMap (le · 4))
  let multi ← completed (args I386.recvmmsg [3,100,1,0,0]) 1 mmsg after
  check "one message, three bytes, pre-state pointer" (spans multi.reads == [(100,32),(200,8)] &&
    spans multi.writes == [(100,32),(300,3)] && multi.issues.isEmpty)
  let short ← completed (args I386.recvmmsg [3,100,8,0,0]) 1 mmsg after
  check "unreadable next header preserves prefix" (spans short.writes == [(100,32),(300,3),(132,32)] &&
    reasons short == [.possibleAttempt 1,.missingInput])
  let xattrs := blocks [(100,[65,0]), (200,le 300 8 ++ le 6 4 ++ le 0 4)]
  let attr ← completed (args Native.getxattrat [0,100,0,100,200,16]) 3 xattrs
  check "nested xattr" (spans attr.writes == [(300,3)])

def metadataTests : IO Unit := do
  -- Two half-open intervals meet at 300 without sharing a byte.
  let cap := Snapshot.ofBytes 300 (le 0 4)
  let reported := Snapshot.ofBytes 300 (le 16 4)
  for s in [Native.recvfrom, I386.recvfrom, X32.recvfrom] do
    let safe ← completed (args s [5,296,4,0,500,300]) 4 cap reported
    check "adjacent payload and cell" (safe.issues.isEmpty && spans safe.writes == [(296,4),(300,4)])
    let clash ← completed (args s [5,299,2,0,500,300]) 2 cap reported
    check "one overlapping byte can increase capacity" (reasons clash == [.metadataOverlap] &&
      spans clash.writes == [(299,2),(300,4),(500,16)])
    let noAddr := (args s [5,300,4,0,0,300]).pre cap
    check "absent sockaddr ignores length cell" (noAddr.objects.issues.isEmpty)
  let name ← completed (args Native.getsockname [5,300,300]) 0 reported cap
  check "address copy overwrote reported size" (reasons name == [.metadataOverlap] &&
    spans name.writes == [(300,4),(300,16)])
  for s in [Native.recvmsg, I386.recvmsg, X32.recvmsg] do
    let w := s.mode.pointerBytes
    let hdr := fun n => [500,n,200,1,0,0,0].flatMap (le · w)
    let pre := blocks [(100,hdr 0), (200,le (100+w) w ++ le 4 w)]
    let post := Snapshot.ofBytes 100 (hdr 16)
    let net ← completed (args s [5,100,0]) 4 pre post
    check "payload overwrites msg_namelen" ((reasons net).contains .metadataOverlap)
  let hdr := fun (ptr n : Nat) => [0,0,ptr,1,0,0,0,n].flatMap (le · 4)
  let post := Snapshot.ofBytes 100 (hdr 200 1 ++ hdr 208 0)
  let pre := fun dst => blocks [(100,hdr 200 0 ++ hdr 208 0),
    (200,[dst,4,500,4].flatMap (le · 4))]
  for dst in [132,208] do
    let multi ← completed (args I386.recvmmsg [5,100,2,0,0]) 2 (pre dst) post
    check "prior payload hits next header or iovec" ((reasons multi).contains .metadataOverlap)
  let timeout ← completed (args I386.recvmmsg_time64 [5,100,2,0,128]) 2 (pre 400) post
  check "timeout overlaps msg_len" ((reasons timeout).contains .metadataOverlap)
  let truncated := blocks [(100,hdr 200 0 ++ (hdr 208 0).take 28),
    (200,[400,4,500,4].flatMap (le · 4))]
  let uncounted ← completed (args I386.recvmmsg [5,100,2,0,0]) 1 truncated post
  check "unreadable msg_len leaves the msghdr usable"
    (reasons uncounted == [.possibleAttempt 1] && (spans uncounted.writes).contains (500,4))
  let send ← completed (args X32.sendmmsg [5,100,2,0]) 1 (pre 400) post
  check "sendmmsg uncounted input ignores stale msg_len"
    ((reasons send).contains (.possibleAttempt 1) && (spans send.reads).contains (500,4))

def conditionalTests : IO Unit := do
  for s in [I386.sched_setaffinity,Native.sched_setaffinity,X32.sched_setaffinity] do
    let a := args s [0,1,256]
    let n := if s.mode == Mode.i386 then 4 else 1
    let pre := a.pre (Snapshot.ofBytes 256 [1,2,3,4])
    check "one-byte CPU mask" (spans pre.objects.reads == [(256,n)] &&
      (pre.objects.reads.head?.bind fun x => x.before.map (·.val.length)) == some n)
    let done ← completed a 0
    check "post CPU mask" (spans done.reads == [(256,n)])
  check "compat CPU mask tail" (spans (args I386.sched_setaffinity [0,5,256]).pre.objects.reads == [(256,8)])
  for s in [Native.msgrcv,I386.msgrcv,X32.msgrcv] do
    let a := args s [5,256,16,0,0x4800]
    check "MSG_COPY imports from the start of msgp" (spans a.pre.objects.reads == [(256,16)])
    let done ← completed a 3
    check "MSG_COPY short return" (spans done.reads == [(256,16)] &&
      spans done.writes == [(256,Rules.kernelWord s + 3)])
    for flags in [0,0x4000,0x6800] do
      check "no valid MSG_COPY" (args s [5,256,16,0,flags]).pre.objects.reads.isEmpty
  for op in [1,3] do
    check "epoll ADD and MOD require event"
      (reasons (args Native.epoll_ctl [3,op,5,0]).pre.objects == [.nullPointer])
  for ptr in [0,256] do
    check "epoll DEL ignores event" (args Native.epoll_ctl [3,2,5,ptr]).pre.objects.isEmpty
  for s in [Native.file_getattr,Native.file_setattr] do
    let f := (args s [3,0,256,32,0x1000]).pre.objects
    check "NULL with AT_EMPTY_PATH" (f.issues.isEmpty && spans (f.flatMap Effect.areas) == [(256,32)])
    check "NULL without AT_EMPTY_PATH" (reasons (args s [3,0,256,32,0]).pre.objects == [.nullPointer])
    check "AT_EMPTY_PATH with non-null name"
      (reasons (args s [3,128,256,32,0x1000]).pre.objects == [.missingInput])
  let noToken ← completed (args Native.map_shadow_stack [0,24,0]) 0x100000000
  check "no token requested" (noToken.writes.isEmpty && noToken.issues.isEmpty)
  let failed ← completed (args Native.map_shadow_stack [0,24,1]) (-22)
  check "no token on error" (failed.writes.isEmpty && !failed.issues.isEmpty)
  let invalid ← completed (args Native.map_shadow_stack [0,7,1]) 0x100000000
  check "invalid token extent" (!invalid.issues.isEmpty)
  for s in [Native.fcntl,I386.fcntl,I386.fcntl64,X32.fcntl] do
    let some r := decodeReturn s (-42) | throw (IO.userError "negative owner")
    check "conventional errno interval" (r.signed == -42 && errno? r.raw == some 42 && r.success?.isNone)
    check "F_GETOWN negative process group" (decide (r.reading (args s [3,9]) = .processGroupOrErrno 42))
    check "F_GETOWN_EX uses the conventional reading" (decide (r.reading (args s [3,16]) = .errnoCandidate 42))
  let req := dispatchWith .syscall (encode (args Native.readv [3,100,1]))
    (Snapshot.ofBytes 100 (le 200 8 ++ le 4 8))
  let other := Snapshot.ofBytes 100 (le 300 8 ++ le 4 8)
  let some reply := req.replyWith? 2 other | throw (IO.userError "raw reply")
  check "raw reply uses caller-supplied snapshot" (spans req.objects.writes == [(200,4)] &&
    spans (req.replyObjects reply).writes == [(300,2)])

def symbolic (s : Signature) : Bool :=
  !(s.uncovered s.rules).isEmpty || s.rules.any fun r =>
    match r with
    | .external .. | .command .. => true
    | _ => false

def coverage (m : Mode) (expected : Nat × Nat × Nat × Nat × Nat) : IO Unit := do
  let all := catalogue m
  let count := fun a => (all.filter fun s => s.availability == a).length
  let vectors := all.filter fun s => s.availability == Availability.vector
  let residual := vectors.filter symbolic
  let scalars := vectors.filter fun s => s.rules.isEmpty
  check "rule coverage" ((all.length, count .reserved, count .stub, scalars.length,
    residual.length) == expected)
  for s in all do
    check s.name (decide (select m.entry s.eax = some s))
    check s.name (s.prototype.fields.all fun f => f.wire != .unused)
    check s.name (s.rules.isEmpty == false || (s.uncovered []).isEmpty)
  IO.println s!"{repr m} {repr expected}"
  IO.println (String.intercalate " " (residual.map Signature.name))

public def main : IO Unit := do
  registerTests
  memoryTests
  nestedTests
  metadataTests
  conditionalTests
  coverage .native (383,16,1,92,61)
  coverage .i386 (459,19,5,111,66)
  coverage .x32 (372,6,0,92,61)

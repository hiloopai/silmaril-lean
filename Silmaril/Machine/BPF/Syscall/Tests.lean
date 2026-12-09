module

import Silmaril.Machine.BPF.Syscall.Thms

/-! Offline C prefixes and pure process traces. No OS calls. -/
namespace Silmaril.Machine.BPF.Syscall.Tests
open Maps (Attr Bytes Batch)

def cfg : Platform := ⟨2, true, fun _ k => Maps.unsigned k⟩
def mem : Memory :=
  ((Memory.empty.install 16 [0,1,2]).install 32 [7,8,9,10,11,12]).install 64
    (List.replicate 32 0xff)

def create (t : Maps.MapType) (ks vs cap : UInt32) (flags : UInt32 := 0) : Attr :=
  .create { fields := ⟨t.code, ks, vs, cap, flags⟩ }

def call (r : Reply) (a : Attr) := invoke cfg r.store r.mem a
def hash := invoke cfg {} mem (create .hash 1 2 2)
def update : Batch := ⟨0,0,16,32,3,3,0,0⟩
def query : Batch := ⟨0,64,68,80,1,3,0,0⟩
def populated := call hash (.batch .update update)

def count (r : Reply) := Maps.read32 r.attr.encode 32
def row (r : Reply) (key : Bytes) := (r.store.resolve 3).bind fun p => p.2.view key

-- Three LP64 command prefixes emitted by the C program in Syscall.md.
def batchBytes : Bytes :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   16,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,
   3,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0]

def nextBytes : Bytes :=
  [0,0,0,0,99,0,0,0]

def openBytes : Bytes :=
  [1,0,0,0,0,0,0,0,8,0,0,0]

example : hash.rc = some 3 := rfl
example : (invokeBytes cfg hash.store mem 26 batchBytes).map
    (fun r => (r.rc, Maps.read32 r.attr 32, (r.store.resolve 3).bind (·.2.view [1]))) =
    some (some (-7), 2, some [[9,10]]) := rfl
example : (invokeBytes cfg hash.store mem 12 nextBytes).map (·.attr) =
    some [0,0,0,0,1,0,0,0] := rfl
example : (invokeBytes cfg hash.store mem 14 openBytes).map
    (fun r => (r.rc, r.store.fds.lookup 4)) = some (some 4, some ⟨1,.ro⟩) := rfl
example : (invokeBytes cfg hash.store mem 26 (batchBytes.take 55)).isNone = true := rfl

-- Exhaustion of capacity, absent-key deletion, truncated input and invalid flags.
example : row populated [0] = some [[7,8]] ∧ row populated [2] = none := ⟨rfl,rfl⟩

def removed := call populated (.batch .delete update)
example : removed.rc = some (-2) ∧ count removed = 2 ∧ row removed [1] = none := ⟨rfl,rfl,rfl⟩

def short := call hash (.batch .update { update with values := 36 })
example : short.rc = some (-14) ∧ count short = 1 ∧ row short [0] = some [[11,12]] :=
  ⟨rfl,rfl,rfl⟩
example : (call hash (.batch .update { update with elemFlags := 1 })).rc = some (-22) := rfl
example : count (call hash (.batch .update { update with elemFlags := 4 })) = 3 := rfl
example : (call hash (.batch .update { update with count := 0, keys := 0 })).rc = some 0 := rfl

-- Hash cursors are four bytes even for one-byte keys.
def page := call populated (.batch .lookup query)
def lastPage := call page (.batch .lookupDelete { query with inBatch := 64 })

example : (page.rc, count page, page.mem.read 64 5, page.mem.read 80 2) =
    (some 0, 1, some [1,0,0,0,0], some [7,8]) := rfl

example : (lastPage.rc, count lastPage, lastPage.mem.read 64 5, row lastPage [1]) =
    (some (-2), 1, some [2,0,0,0,1], none) := rfl

def collision : Platform := { cfg with bucket := fun _ _ => 1 }
def blocked := invoke collision populated.store mem (.batch .lookupDelete query)
def retry := invoke collision blocked.store blocked.mem
  (.batch .lookupDelete { query with inBatch := 64, count := 2 })

example : (blocked.rc, count blocked, blocked.mem.read 64 4, row blocked [1]) =
    (some (-28), 0, some [1,0,0,0], some [[9,10]]) := rfl
example : (retry.rc, count retry, retry.mem.read 68 2, row retry [1]) =
    (some (-2), 2, some [1,0], none) := rfl

def fault := call populated (.batch .lookupDelete { query with values := 0 })
example : (fault.rc, count fault, fault.mem.read 68 1, row fault [0], row fault [1]) =
    (some (-14), 0, some [0], none, some [[9,10]]) := rfl
example : (call populated (.batch .lookup { query with flags := 1 })).rc = some (-22) := rfl

-- Generic array lookup resumes *after* the previous key.
def arr := invoke cfg {} mem (create .array 4 2 2)
def arrayPage := call arr (.batch .lookup query)
def arrayEnd := call arrayPage (.batch .lookup { query with inBatch := 64, count := 2 })

example : (arrayEnd.rc, count arrayEnd, arrayEnd.mem.read 64 8, arrayEnd.mem.read 80 2) =
    (some (-2), 1, some [1,0,0,0,1,0,0,0], some [0,0]) := rfl
example : (call arr (.batch .lookup { query with count := 2 })).rc = some 0 := rfl
example : (call arr (.batch .delete query)).rc = some (-524) := rfl
example : count (call arr (.batch .lookup { query with outBatch := 0 })) = 1 := rfl
example : count (call populated (.batch .lookup { query with outBatch := 0 })) = 0 := rfl

-- Two keys, each with two CPU values of three bytes padded to eight.
def lanes : Bytes :=
  [1,2,3,0,0,0,0,0,4,5,6,0,0,0,0,0,7,8,9,0,0,0,0,0,10,11,12,0,0,0,0,0]

def perCpu (array : Bool) : Reply :=
  let keys := if array then Maps.u32 0 ++ Maps.u32 1 else [0,1]
  let input := ((mem.install 16 keys).install 32 lanes).install 80 (List.replicate 32 0)
  let spec := if array then create .percpuArray 4 3 2 else create .percpuHash 1 3 2
  let s := invoke cfg {} input spec
  let t := call s (.batch .update { update with count := 2 })
  call t (.batch .lookup { query with count := 2 })

example : (perCpu true).rc = some 0 ∧ (perCpu true).mem.read 80 32 = some lanes := ⟨rfl,rfl⟩
example : (perCpu false).rc = some (-2) ∧ (perCpu false).mem.read 80 32 = some lanes := ⟨rfl,rfl⟩

-- One object, several modes, shared freeze and last-close collection.
def reader := call hash (.fdById 1 0 8)
def writer := call reader (.fdById 1 0 16)
def changed := call writer (.update ⟨5,16,32,0⟩)
def readBack := call changed (.lookup ⟨4,16,80,0⟩)
def frozen := call changed (.freeze 3)

example : readBack.rc = some 0 ∧ readBack.mem.read 80 2 = some [7,8] := ⟨rfl,rfl⟩
example : (call changed (.lookup ⟨5,16,80,0⟩)).rc = some (-1) := rfl
example : (call changed (.freeze 4)).rc = some (-1) := rfl
example : (call frozen (.batch .update { update with fd := 5 })).rc = some (-1) := rfl
example : (call frozen (.lookup ⟨4,16,80,0⟩)).mem.read 80 2 = some [7,8] := rfl
example : (call frozen (.freeze 3)).rc = some (-1) := rfl
example : (call reader (.fdById 1 0 24)).rc = some (-22) := rfl
example : (call reader (.fdById 12 0 0)).rc = some (-2) := rfl
example : (invoke { cfg with admin := false } hash.store mem (.nextId 0 0)).rc = some (-1) := rfl
example : (call hash (.nextId 0x7fffffff 0)).rc = some (-22) := rfl

def closed : Maps.Result (UInt32 × Maps.Result UInt32 × Option Int) := do
  let (s, fd) ← hash.store.dup 3
  let s ← s.close 3
  let live ← s.nextId true 0
  let s ← s.close fd
  return (live, s.nextId true 0, (invoke cfg s mem (.freeze fd)).rc)

example : closed = .ok (1, .error .noent, some (-9)) := rfl

def seq := invoke cfg {} mem (create .queue 0 2 2)
example : (call seq (.batch .update update)).rc = some (-524) := rfl

def popped := call (call seq (.update ⟨3,0,32,0⟩)) (.lookupDelete ⟨3,0,0,0⟩)
example : popped.rc = some (-14) ∧ (call popped (.lookup ⟨3,0,80,0⟩)).rc = some (-2) :=
  ⟨rfl,rfl⟩

def many := call (call populated (create .hash 1 2 1 8)) (create .stack 0 2 1)

example : many.store.fds.lookup 4 = some ⟨2,.ro⟩ := rfl
example : row many [1] = some [[9,10]] := rfl
example : (many.store.close 4).bind (fun s => s.nextId true 1) = .ok 3 := rfl

end Silmaril.Machine.BPF.Syscall.Tests

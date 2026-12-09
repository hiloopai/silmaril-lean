module

import Silmaril.Machine.BPF.Maps.Thms

/-! Offline C layout fixtures and sequential operation traces.
The C oracle and its provenance are in `docs/projects/bpf/Maps.md`. -/

namespace Silmaril.Machine.BPF.Maps.Tests

def paddedKey : Bytes := [0xaa, 0, 0, 0] ++ u32 0x12345678
def hashSpec : Spec := ⟨.hash, 8, 8, 257, 1⟩

def create : Create :=
  { fields := hashSpec.fields, innerMapFd := 6, numaNode := 7,
    name := #v[116,101,115,116,0,0,0,0,0,0,0,0,0,0,0,0],
    ifindex := 8, btfFd := 9, keyId := 10, valueId := 11, vmlinuxValueId := 12,
    mapExtra := 0x123456789abcdef0, valueTypeBtfObjFd := -1, mapTokenFd := -2,
    exclProgHash := 0xfedcba9876543210, exclProgHashSize := 32 }

def elem : Elem := ⟨3, 0x1122334455667788, 0x8877665544332211, exist⟩
def batch : Batch := ⟨1, 2, 3, 4, 257, 5, 6, 7⟩

example : paddedKey =
    [0xaa, 0, 0, 0, 0x78, 0x56, 0x34, 0x12] := by decide +kernel

example : hashSpec.fields.encode =
    [1, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0,
     1, 1, 0, 0, 1, 0, 0, 0] := by decide +kernel

example : create.encode =
    [1, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0,
     1, 1, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0,
     7, 0, 0, 0, 0x74, 0x65, 0x73, 0x74, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0,
     9, 0, 0, 0, 0x0a, 0, 0, 0, 0x0b, 0, 0, 0,
     0x0c, 0, 0, 0, 0xf0, 0xde, 0xbc, 0x9a, 0x78, 0x56, 0x34, 0x12,
     0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x10, 0x32, 0x54, 0x76,
     0x98, 0xba, 0xdc, 0xfe, 0x20, 0, 0, 0] := by decide +kernel

example : elem.encode =
    [3, 0, 0, 0, 0, 0, 0, 0, 0x88, 0x77, 0x66, 0x55,
     0x44, 0x33, 0x22, 0x11, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
     2, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

example : batch.encode =
    [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
     0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
     4, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
     5, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0,
     7, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

example : MapType.ofCode 34 = none := by decide +kernel
example : Attr.decode 22 [3] = some (.freeze 3) := by decide +kernel
example : Attr.decode 22 [3,0,0,0,1] = none := by decide +kernel
example : Attr.decode 3 [3,0,0,0,9,8,7,6,1] = some (.delete 3 1) := by decide +kernel
example : Attr.decode 3 elem.encode = none := by decide +kernel
example : Attr.decode 5 [] = none := by decide +kernel
example : Legacy.decode (hashSpec.fields.encode ++ [0]) = none := by decide +kernel

/-- GCC fixture, with type IDs local to this object. -/
def inner : List Btf.Member :=
  [⟨"type", .ptr (.array 1 .int)⟩, ⟨"max_entries", .ptr (.array 257 .int)⟩,
   ⟨"map_flags", .ptr (.array 1 .int)⟩, ⟨"key", .ptr (.object 75 8)⟩,
   ⟨"value", .ptr (.object 12 8)⟩]

def outer : List Btf.Member :=
  [⟨"type", .ptr (.array 12 .int)⟩, ⟨"max_entries", .ptr (.array 2 .int)⟩,
   ⟨"key", .ptr (.object 9 4)⟩, ⟨"values", .array 0 (.ptr (.structRef 76))⟩]

def resolve : Btf.Structs := fun id => if id == 76 then some inner else none

example : Btf.parse resolve outer =
    some ⟨{ spec := ⟨.arrayOfMaps, 4, 4, 2, 0⟩, keyId := 9 },
          some { spec := hashSpec, keyId := 75, valueId := 12 }⟩ := by decide +kernel
example : Btf.parse resolve (inner ++ [⟨"key_size", Btf.uint 4⟩]) = none := by decide +kernel
example : Btf.parse resolve (outer ++ [⟨"pinning", Btf.uint 1⟩]) = none := by decide +kernel
example : Btf.parse (fun _ => some outer) outer = none := by decide +kernel
example : Btf.parse resolve [⟨"type", .array 1 (.ptr .int)⟩] = none := by decide +kernel
example : Btf.parse resolve (outer.dropLast ++
    [⟨"values", .array 1 (.ptr (.structRef 76))⟩]) = none := by decide +kernel
example : Btf.parse resolve (inner ++
    [⟨"pinning", Btf.uint 1⟩, ⟨"numa_node", Btf.uint 3⟩, ⟨"map_extra", Btf.ulong 0x100000000⟩]) =
    some ⟨⟨hashSpec, 75, 12, 3, 0x100000000, true⟩, none⟩ := by decide +kernel

def createOuter : Result Outer := do
  let some d := Btf.parse resolve outer | throw .outside
  let c := d.outer.create 3 5
  c.initialOuter (fun fd => if fd == 5 then some ⟨42, hashSpec⟩ else none)

example : createOuter = .ok ⟨⟨.arrayOfMaps, 4, 4, 2, 0⟩, hashSpec, []⟩ := rfl

def outerTrace : Result (Bytes × Option MapRef) := do
  let some d := Btf.parse resolve outer | throw .outside
  let m ← d.initialOuter
  let dir := fun fd => if fd == 5 then some (MapRef.mk 42 hashSpec) else none
  let m ← m.update dir (u32 1) 5 anyFlag
  return (← m.lookupId (u32 1), m.lookup (u32 1))

example : outerTrace = .ok ([42,0,0,0], some ⟨42,hashSpec⟩) := rfl

def hashOuter : Outer := ⟨⟨.hashOfMaps, 1, 4, 1, 0⟩, hashSpec, []⟩

example : hashOuter.update (fun _ => none) [0] 6 anyFlag = .error .badFd := rfl
example : hashOuter.update (fun _ => some ⟨6, { hashSpec with valueSize := 4 }⟩)
    [0] 6 anyFlag = .error .invalid := rfl
example : hashSpec.acceptsInner { hashSpec with maxEntries := 10 } = true := rfl
example : (Spec.mk .array 4 1 1 0).acceptsInner ⟨.array, 4, 1, 2, 0⟩ = false := rfl

example : Btf.parse resolve [⟨"type", Btf.uint 3⟩, ⟨"max_entries", Btf.uint 2⟩,
    ⟨"key_size", Btf.uint 4⟩, ⟨"values", .array 0 (.ptr .funcProto)⟩] =
    some { outer := { spec := ⟨.progArray, 4, 4, 2, 0⟩ } } := by decide +kernel

def plain (t : MapType) (ks vs cap : UInt32) : State :=
  { spec := ⟨t, ks, vs, cap, 0⟩, cpus := 2 }

example : (Spec.mk .array 2 4 2 0).initial 2 = .error .invalid := rfl
example : (Spec.mk .lruHash 4 4 1 0).initial 2 = .error .outside := rfl
example : (Spec.mk .queue 0 1 0 0).initial 2 = .error .invalid := rfl

/-- Same named C fields, different internal padding, different hash key. -/
def hashTrace : Result (Option Slots × Result State × Result State × Option Slots) := do
  let m ← (plain .hash 8 1 1).put paddedKey [[9]] noExist
  let other := paddedKey.set 1 1
  let errors := (m.put other [[2]] anyFlag, m.put paddedKey [[2]] noExist)
  let m ← m.put paddedKey [[3]] exist
  return (m.view other, errors.1, errors.2, m.view paddedKey)

example : hashTrace = .ok (none, .error .tooBig, .error .exists, some [[3]]) := rfl
example : (plain .hash 1 1 1).put [1] [[4]] exist = .error .noent := rfl

def arr := plain .array 4 2 2
example : arr.view (u32 1) = some [[0,0]] := rfl
example : arr.view (u32 2) = none := rfl
example : arr.put (u32 2) [[1,2]] anyFlag = .error .tooBig := rfl
example : arr.put (u32 1) [[1,2]] noExist = .error .exists := rfl
example : arr.put (u32 1) [[1,2]] lockFlag = .error .invalid := rfl
example : arr.delete (u32 0) = .error .invalid := rfl
example : arr.nextKey (some (u32 2)) = .ok (u32 0) := rfl
example : arr.nextKey (some (u32 1)) = .error .noent := rfl
example : (plain .percpuArray 4 3 1).view (u32 0) = some [[0,0,0],[0,0,0]] := rfl

def mem : Read := fun addr _ =>
  if addr == 8 then some [5]
  else if addr == 16 then some [1,2,3,0,0,0,0,0,4,5,6,0,0,0,0,0]
  else none

def pc := plain .percpuHash 1 3 1
def upd := Attr.update ⟨3,8,16,0⟩

/-- Command bytes → update all CPUs → helper update on CPU 1 →
lookup-and-delete copies both slots and removes the entire key. -/
def cpuTrace : Result (Option (UInt64 × Bytes) × HelperReply) := do
  let r ← pc.syscallBytes 3 mem 2 upd.encode
  let (m, _) ← r.state.helper 1 (.update [5] [9,8,7] exist)
  let r ← m.syscall 3 mem (.lookupDelete ⟨3,8,24,0⟩)
  let (_, ptr) ← r.state.helper 0 (.lookup [5])
  return (r.write, ptr)

example : cpuTrace = .ok (some (24,[1,2,3,0,0,0,0,0,9,8,7,0,0,0,0,0]), .pointer none) := rfl
example : pc.syscall 7 mem upd = .error .badFd := rfl
example : pc.syscall 3 (fun _ _ => none) upd = .error .fault := rfl

def freezeTrace : Result (Result Reply × Option Bytes × HelperReply) := do
  let r ← pc.syscall 3 mem (.freeze 3)
  let (m, _) ← r.state.helper 1 (.update [5] [1,2,3] noExist)
  let (_, ptr) ← m.helper 1 (.lookupCpu [5] 0)
  return (m.syscall 3 mem upd, (ValueRef.mk [5] 0).read m, ptr)

example : freezeTrace = .ok (.error .perm, some [0,0,0], .pointer (some ⟨[5],0⟩)) := rfl

def sequenceTrace (t : MapType) : Result (Result State × Bytes × Bytes × Result (State × Bytes)) := do
  let m ← (plain t 0 1 2).push [1] anyFlag
  let m ← m.push [2] anyFlag
  let full := m.push [3] anyFlag
  let m ← m.push [3] exist
  let (m, a) ← m.peekPop true
  let (m, b) ← m.peekPop true
  return (full, a, b, m.peekPop false)

example : sequenceTrace .queue = .ok (.error .tooBig, [2], [3], .error .noent) := rfl
example : sequenceTrace .stack = .ok (.error .tooBig, [3], [2], .error .noent) := rfl
example : (plain .queue 0 1 1).push [1] noExist = .error .invalid := rfl
example : (plain .stack 0 1 1).syscall 3 mem upd = .error .invalid := rfl

end Silmaril.Machine.BPF.Maps.Tests

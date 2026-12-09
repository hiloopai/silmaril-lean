module

import Silmaril.Machine.BPF.SpecialMaps.Thms

/-! Offline traces and pinned LE Jenkins vectors. See SpecialMaps.md for the oracle. -/

namespace Silmaril.Machine.BPF.SpecialMaps.Tests
open Maps (Bytes Spec Create MapType Attr u32 u64 Table)

def attr (t : MapType) (k v n : UInt32) (flags : UInt32 := 0) : Create :=
  { fields := (⟨t,k,v,n,flags⟩ : Spec).fields }

def localAttr (t : MapType) : Create :=
  { attr t 4 1 0 1 with keyId := 1, valueId := 2, btfFd := 8 }

def samples : List Create :=
  [attr .progArray 4 4 1, attr .perfEventArray 4 4 1 2048, attr .stackTrace 4 16 3,
   attr .cgroupArray 4 4 1, attr .lruHash 1 1 2, attr .lruPercpuHash 1 1 2,
   attr .lpmTrie 5 1 3 1, attr .devmap 4 8 1, attr .sockmap 4 8 2, attr .cpumap 4 4 2,
   attr .xskmap 4 4 2, attr .sockhash 1 8 3, attr .cgroupStorageDeprecated 16 1 0,
   attr .reuseportSockarray 4 8 2, attr .percpuCgroupStorageDeprecated 8 1 0,
   localAttr .skStorage, attr .devmapHash 4 4 2,
   { attr .structOps 4 64 1 8192 with vmlinuxValueId := 7 },
   attr .ringbuf 0 0 4096, localAttr .inodeStorage, localAttr .taskStorage,
   attr .bloomFilter 0 1 2, attr .userRingbuf 0 0 4096, localAttr .cgrpStorage,
   attr .arena 0 0 3 1024]

example : samples.filterMap (fun c => ((initial c 2 99).toOption.map (·.spec.kind.code))) =
    [3,4,7,8,9,10,11,14,15,16,17,18,19,20,21,24,25,26,27,28,29,30,31,32,33] :=
  by decide +kernel

def err {α : Type} (r : Result α) : Option Error :=
  match r with | .error e => some e | .ok _ => none

example : [attr .lpmTrie 5 1 3, attr .ringbuf 0 0 12288, attr .taskStorage 4 1 0 1,
    { attr .bloomFilter 0 1 1 with mapExtra := 16 }, attr .stackTrace 4 8 2 32].all
    (fun c => err (checkCreate c) == some (.common .invalid)) := by decide +kernel

example : err (checkCreate { attr .arena 0 0 2 1024 with mapExtra := 0xfffff000 }) =
    some .range := by decide +kernel

def lruTrace : Maps.Result (List Bytes × Option Maps.Slots) := do
  let m := Lru.empty ⟨.lruPercpuHash,1,1,2,0⟩ 2
  let (m,_) ← Lru.helper m 1 (.update [1] [8] 1)
  let m ← Lru.updateBuffer m [2] (Maps.pack 1 [[3],[4]]) 0
  let (m,_) ← Lru.helper m 0 (.lookup [1])
  let (m,_) ← m.readBuffer [2] false
  let (m,_) ← Lru.helper m 0 (.update [3] [9] 0)
  return (m.table.map Prod.fst,m.view [1])

example : lruTrace.toOption = some ([[3],[1]],some [[0],[8]]) := by decide +kernel

def reclaimed : Option (Option Maps.Slots × Option Error) := do
  let m := Lru.empty ⟨.lruHash,1,1,1,0⟩ 1
  let full ← (Lru.updateBuffer m [1] [3] 0).toOption
  let (rest,e) := Lru.reclaimUpdate full [1] [4] 2 (some [[1]])
  return (rest.view [1],e)

example : reclaimed = some (none,some (.common .noent)) := by decide +kernel

def trie : Spec := ⟨.lpmTrie,6,1,3,1⟩
def path (n : UInt32) (tailByte : UInt8) : Bytes := u32 n ++ [0xab,tailByte]

def prefixes : Result (List Trie.Entry) := do
  let xs ← Trie.update trie [] (path 0 9) [0] 1
  let xs ← Trie.update trie xs (path 9 0x80) [1] 1
  Trie.update trie xs (path 16 0xff) [2] 1

def trieTrace : Option (List (Option Bytes)) := do
  let xs ← prefixes.toOption
  let ys ← (Trie.delete trie xs (path 9 0xfe)).toOption
  return [Trie.lookup trie xs (path 16 0xfe), Trie.lookup trie xs (path 8 0xff),
    Trie.lookup trie xs (path 16 0xff), Trie.lookup trie ys (path 16 0xfe),
    Trie.lookup trie xs (path 17 0xff), Trie.next trie xs none,
    Trie.next trie xs (some (path 16 0xff))]

example : trieTrace = some [some [1],some [0],some [2],some [0],none,
    some (path 16 0xff),some (path 9 0x80)] := by decide +kernel

example : (prefixes.toOption.map fun xs =>
    [err (Trie.update trie xs (path 9 0xff) [9] 1),
     err (Trie.update trie xs (path 10 0xff) [9] 2),
     err (Trie.update trie xs (path 10 0xff) [9] 0)]) =
    some [some (.common .exists),some (.common .noent),some .noSpace] := by decide +kernel

def hashes : List UInt32 :=
  ((List.range 29).map fun n => Jenkins.hash ((List.range n).map Nat.toUInt8) 0xfffffff0) ++
  ((List.range 6).map fun i => Jenkins.hash (u64 i.toUInt64) 0)

example : hashes = [
    0xdeadbedf,0x7430accb,0x0da17ed4,0x3cd44f08,0x1632963d,0x2e21f287,0xda4ed77c,
    0xcfe50ad3,0x19dddfc6,0x1f7aa138,0xe2b54094,0x212bcb03,0x9331b836,0xb3f4c047,
    0x7675b9f5,0x5af44aeb,0x4d9e7863,0x6126a4e7,0xf8989e49,0xc6dc7035,0x0cd3e88f,
    0x6d96ef7d,0xf7ced4cd,0x0fb96c94,0xd6c75958,0x58afecd6,0xce3faaae,0xe2d8e845,
    0x36a2bf0e,0x58c184bf,0x5543253f,0x66b24bb9,0x5ed29de3,0x4c97a430,0xd8623c4e] :=
  by decide +kernel

def objects : Objects := ⟨fun _ fd => .ok (100 + fd.toUInt64), (· == 7)⟩

def invoke (m : State) (k v : Bytes) (a : Attr) : Result Reply :=
  let mem : Maps.Read := fun addr _ =>
    if addr == 8 then some k else if addr == 16 then some v else none
  m.syscallBytes objects 3 mem a.cmd a.encode

def bloomTrace : Result (Option (UInt64 × Bytes) × Option Error) := do
  let m ← initial { attr .bloomFilter 0 1 1 64 with mapExtra := 1 } 1 99
  let r ← invoke m [] [1] (.update ⟨3,0,16,0⟩)
  -- 1 and 2 both set bit 59. Lookup is a test of the input bytes.
  let hit ← invoke r.state [] [2] (.lookup ⟨3,0,16,0⟩)
  return (hit.write,err (invoke hit.state [] [3] (.lookup ⟨3,0,16,0⟩)))

example : bloomTrace.toOption = some (none,some (.common .noent)) := by decide +kernel
example : (Bloom.empty ⟨.bloomFilter,0,1,0xffffffff,0⟩ 0 99).bits = 2^32 :=
  by decide +kernel

def stackTrace : Result (UInt32 × Option Error × Option Bytes) := do
  let s : Spec := ⟨.stackTrace,4,16,3,0⟩
  let record := fun xs ips f => Trace.getId s xs [] ips (fun _ => none) f
  let (xs,id) ← record [] [9,1] 257
  let clash := record xs [3] 256
  let (ys,_) ← record xs [3] (256 + 1024)
  return (id,err clash,Trace.extract s ys (u32 id))

example : stackTrace.toOption = some (3,some (.common .exists),some (u64 3 ++ u64 0)) :=
  by decide +kernel

def takeTrace : Result (Option (UInt64 × Bytes) × Option Error) := do
  let m ← initial (attr .stackTrace 4 8 3) 1 0
  let (xs,id) ← Trace.getId m.spec [] [1] [] (fun _ => none) 0
  let a := Attr.lookupDelete ⟨3,8,16,0⟩
  let r ← invoke { m with body := .trace xs } (u32 id) [] a
  return (r.write,err (invoke r.state (u32 id) [] a))

example : takeTrace.toOption = some (some (16,u64 1),some (.common .noent)) :=
  by decide +kernel

def buildIds : Result (Option Error × UInt32) := do
  let s : Spec := ⟨.stackTrace,4,32,1,32⟩
  let record := fun xs f => Trace.getId s xs [1] [] (fun _ => none) f
  let (xs,_) ← record [] 0
  let (_,id) ← record xs 512
  return (err (record xs 0),id)

example : buildIds.toOption = some (some .noMem,0) := by decide +kernel

def bpfRing : Ring.Buffer := { side := .bpf, capacity := 4096 }
def userRing : Ring.Buffer := { side := .user, capacity := 4096 }

example : (Ring.bpfReserve bpfRing 4088 0).isNone := by decide +kernel
example : (Ring.userReserve userRing 4088).toOption.isSome := by decide +kernel
example : (Ring.bpfReserve bpfRing 0 1).isNone := by decide +kernel

def stream : Option (List Nat × List Bool × Option Bytes) := do
  let (b,t) ← Ring.bpfReserve bpfRing 4080 0
  let (b,_) ← (Ring.commit b t none).toOption
  let (b,_) ← Ring.consume b
  let (b,t) ← Ring.bpfReserve b 1 0
  let (b,u) ← Ring.bpfReserve b 2 0
  let (b,w) ← (Ring.commit b u (some [7,8])).toOption
  let blocked := (Ring.consume b).isNone
  let word := (← b.records.head?).lenWord
  let (b,notify) ← (Ring.commit b t none).toOption
  let twice := (Ring.commit b t none).toOption.isSome
  let (b,ignored) ← Ring.consume b
  let (b,v) ← Ring.consume b
  return ([b.offset t,b.offset u,word.toNat,b.used,b.consumer],
    [w,blocked,notify,twice,ignored.isNone],v)

example : stream = some ([4088,8,0x80000001,0,4120],
    [false,true,true,false,true],some [7,8]) := by decide +kernel

def drain : Result (List Bytes × Nat × Bool × List Bytes) := do
  let (b,a) ← Ring.userReserve userRing 0
  let (b,c) ← Ring.userReserve b 1
  let (b,d) ← Ring.userReserve b 1
  let (b,_) ← Ring.commit b a none
  let (b,_) ← Ring.commit b c (some [4])
  let (b,_) ← Ring.commit b d (some [5])
  let first := Ring.userDrain b (fun _ => true) 1
  let rest := Ring.userDrain first.buffer (fun _ => false) 0
  return (first.delivered,first.buffer.consumer,first.notify,rest.delivered)

example : drain.toOption = some ([[4]],24,false,[[5]]) := by decide +kernel
example : (Ring.output bpfRing [0] 3).toOption.map Prod.snd = some true := by decide +kernel

def largeUserSample : Option (Nat × Option Error) := do
  let (b,t) ← (Ring.userReserve { userRing with capacity := 2^25 } 0).toOption
  let (b,_) ← (Ring.commit b t none).toOption
  let (b,_) ← (Ring.userReserve b (2^24)).toOption
  let d := Ring.userDrain b (fun _ => false) 0
  return (d.buffer.consumer,d.error)

example : largeUserSample = some (8,some (.common .tooBig)) := by decide +kernel

def programTrace : Result (Option UInt32 × Option (UInt64 × Bytes) × Option Error) := do
  let m ← initial (attr .progArray 4 4 2) 1 0
  let add ← invoke m (u32 1) (u32 7) (.update ⟨3,8,16,0⟩)
  let frozen ← invoke add.state [] [] (.freeze 3)
  let r ← invoke frozen.state (u32 1) [] (.lookup ⟨3,8,16,0⟩)
  return (r.state.program 1, r.write, err (invoke r.state (u32 1) [] (.delete 3 8)))

example : programTrace.toOption = some (some 107,some (16,u32 107),some (.common .perm)) :=
  by decide +kernel

def devTrace : Result (Bytes × List Refs.Decision) := do
  let s : Spec := ⟨.devmapHash,4,8,1,0⟩
  let xs ← Refs.update s 1 objects [] (u32 32) (u32 7 ++ u32 8) 2
  let r := Refs.redirect s.kind xs
  return (← Refs.lookup s xs (u32 32), [← r 32 0, ← r 2 3, ← r 2 24, ← r 32 4])

example : devTrace.toOption = some (u32 7 ++ u32 108,
    [.single 32 (.redirect 7 108),.fallback 3,.broadcast true,.fallback 0]) :=
  by decide +kernel

example : err (Refs.update ⟨.cpumap,4,4,3,0⟩ 2 objects [] (u32 2) (u32 16) 0) =
    some .noDevice := by decide +kernel

example : err (Refs.update ⟨.devmap,4,4,3,0⟩ 2 objects [] (u32 0) (u32 7) 1) =
    some (.common .exists) := by decide +kernel

def fdLookup (kind : MapType) (width : UInt32) : Result Bytes := do
  let s : Spec := ⟨kind,4,width,1,0⟩
  let xs ← Refs.update s 1 objects [] (u32 0) ((u64 9).take width.toNat) 0
  Refs.lookup s xs (u32 0)

example : [MapType.sockmap,.sockhash,.reuseportSockarray].all
    (fun t => (fdLookup t 8).toOption == some (u64 109) && err (fdLookup t 4) == some .noSpace) :=
  by decide +kernel

example : [MapType.perfEventArray,.cgroupArray,.xskmap].map (fun t => err (fdLookup t 4)) =
    [some (.common .notSupp),some (.common .notSupp),some .opNotSupp] := by decide +kernel

def aliased (t : MapType) : Result Bytes := do
  let m ← initial (localAttr t) 1 0
  let env := { objects with resolve := fun _ _ => .ok 333 }
  let body ← m.putElem env (u32 5) [9] 1
  let (_,v) ← ({ m with body } : State).readElem env (u32 6) false
  return v

example : [MapType.skStorage,.inodeStorage,.taskStorage,.cgrpStorage].all
    (fun t => (aliased t).toOption == some [9]) := by decide +kernel

example : (Storage.get ⟨.taskStorage,4,2,0,1⟩ [] 5 none 1).2 = some [0,0] :=
  by decide +kernel

def legacy : Option Bytes := do
  let s : Spec := ⟨.percpuCgroupStorageDeprecated,16,1,0,0⟩
  let key := u64 12 ++ u32 7
  let xs := Storage.attach s 2 [] (key ++ u32 27)
  let ys ← (Storage.replace xs (key ++ u32 99) (Maps.pack 1 [[1],[2]]) 2).toOption
  Storage.current s ys (key ++ u32 0) 1

example : legacy = some [2] := by decide +kernel

example : ((Ops.init.install false 0 [1] 0).toOption.bind
    fun o => (o.unregister false).toOption) = some (.toBeFree [1]) := by decide +kernel

example : err ((Ops.ready [0]).unregister true) = some .opNotSupp := by decide +kernel

example : ((Arena.claim ⟨0,4,[]⟩ 1 2).map fun a =>
    ((a.claim 2 1).isNone,(a.release 1 1).live)) = some (true,[2]) := by decide +kernel

end Silmaril.Machine.BPF.SpecialMaps.Tests

module

public import Silmaril.Machine.BPF.Maps.Declarations

/-! Linux v6.18, little-endian LP64. Pointer fields contain numeric addresses.
`Attr.encode` ends at the last command field, before C tail padding. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Maps

abbrev Bytes := List UInt8

def little : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, x => x.toUInt8 :: little n (x / 256)

def unsigned : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * unsigned bs

def u32 (x : UInt32) : Bytes := little 4 x.toNat
def u64 (x : UInt64) : Bytes := little 8 x.toNat

def read32 (bs : Bytes) (off : Nat) : UInt32 :=
  (unsigned ((bs.drop off).take 4)).toUInt32

def read64 (bs : Bytes) (off : Nat) : UInt64 :=
  (unsigned ((bs.drop off).take 8)).toUInt64

def Legacy.encode (d : Legacy) : Bytes :=
  u32 d.mapType ++ u32 d.keySize ++ u32 d.valueSize ++ u32 d.maxEntries ++ u32 d.mapFlags

def Legacy.decode (bs : Bytes) : Option Legacy :=
  if bs.length != 20 then none else
    some ⟨read32 bs 0, read32 bs 4, read32 bs 8, read32 bs 12, read32 bs 16⟩

/-- Field order matches the anonymous create struct. The first five words
have the same layout as Legacy. Name bytes include any terminating NUL. -/
structure Create where
  fields : Legacy
  innerMapFd : UInt32 := 0
  numaNode : UInt32 := 0
  name : Vector UInt8 16 := Vector.replicate 16 0
  ifindex : UInt32 := 0
  btfFd : UInt32 := 0
  keyId : UInt32 := 0
  valueId : UInt32 := 0
  vmlinuxValueId : UInt32 := 0
  mapExtra : UInt64 := 0
  valueTypeBtfObjFd : Int32 := 0
  mapTokenFd : Int32 := 0
  exclProgHash : UInt64 := 0
  exclProgHashSize : UInt32 := 0
  deriving DecidableEq, Repr

def Spec.fields (s : Spec) : Legacy :=
  ⟨s.kind.code, s.keySize, s.valueSize, s.maxEntries, s.flags⟩

/-- Type-specific suppression of BTF in libbpf's first create attempt. -/
def MapType.omitsBtf : MapType → Bool
  | .perfEventArray | .cgroupArray | .stackTrace | .arrayOfMaps | .hashOfMaps
  | .devmap | .devmapHash | .cpumap | .xskmap | .sockmap | .sockhash
  | .queue | .stack | .arena => true
  | _ => false

/-- The caller resolves file descriptors. Pinning is a separate loader action. -/
def Btf.Decl.create (d : Btf.Decl) (btfFd innerMapFd : UInt32) : Create :=
  let omitIds := d.spec.kind.omitsBtf
  { fields := d.spec.fields, innerMapFd, numaNode := d.numaNode, mapExtra := d.mapExtra,
    btfFd := if omitIds then 0 else btfFd,
    keyId := if omitIds then 0 else d.keyId,
    valueId := if omitIds || d.spec.kind == .structOps then 0 else d.valueId }

def Create.encode (c : Create) : Bytes :=
  c.fields.encode ++ u32 c.innerMapFd ++ u32 c.numaNode ++ c.name.toList ++
  u32 c.ifindex ++ u32 c.btfFd ++ u32 c.keyId ++ u32 c.valueId ++ u32 c.vmlinuxValueId ++
  u64 c.mapExtra ++ u32 c.valueTypeBtfObjFd.toUInt32 ++ u32 c.mapTokenFd.toUInt32 ++
  u64 c.exclProgHash ++ u32 c.exclProgHashSize

structure Elem where
  fd : UInt32
  key : UInt64
  value : UInt64
  flags : UInt64 := 0
  deriving DecidableEq, Repr

/-- Four bytes of internal padding before the aligned key pointer. -/
def fdKey (fd : UInt32) (key : UInt64) : Bytes := u32 fd ++ u32 0 ++ u64 key

def Elem.encode (e : Elem) : Bytes := fdKey e.fd e.key ++ u64 e.value ++ u64 e.flags

structure Batch where
  inBatch : UInt64
  outBatch : UInt64
  keys : UInt64
  values : UInt64
  count : UInt32
  fd : UInt32
  elemFlags : UInt64
  flags : UInt64
  deriving DecidableEq, Repr

def Batch.encode (b : Batch) : Bytes :=
  u64 b.inBatch ++ u64 b.outBatch ++ u64 b.keys ++ u64 b.values ++
  u32 b.count ++ u32 b.fd ++ u64 b.elemFlags ++ u64 b.flags

inductive BatchOp where
  | lookup | lookupDelete | update | delete
  deriving DecidableEq, Repr

/-- One payload per map command. The next-key pointer aliases the value
pointer. The ID commands share their first word and have different extents. -/
inductive Attr where
  | create (a : Create)
  | lookup (a : Elem)
  | update (a : Elem)
  | delete (fd : UInt32) (key : UInt64)
  | nextKey (fd : UInt32) (key next : UInt64)
  | nextId (start next : UInt32)
  | fdById (id next openFlags : UInt32)
  | lookupDelete (a : Elem)
  | freeze (fd : UInt32)
  | batch (op : BatchOp) (a : Batch)
  deriving DecidableEq, Repr

def Attr.cmd : Attr → UInt32
  | .create _ => 0
  | .lookup _ => 1
  | .update _ => 2
  | .delete .. => 3
  | .nextKey .. => 4
  | .nextId .. => 12
  | .fdById .. => 14
  | .lookupDelete _ => 21
  | .freeze _ => 22
  | .batch op _ => 24 + op.ctorIdx.toUInt32

def Attr.extent : Attr → Nat
  | .create _ => 92
  | .lookup _ | .update _ | .lookupDelete _ => 32
  | .delete .. => 16
  | .nextKey .. => 24
  | .nextId .. => 8
  | .fdById .. => 12
  | .freeze _ => 4
  | .batch .. => 56

def Attr.encode : Attr → Bytes
  | .create c => c.encode
  | .lookup e | .update e | .lookupDelete e => e.encode
  | .delete fd key => fdKey fd key
  | .nextKey fd key next => fdKey fd key ++ u64 next
  | .nextId start next => u32 start ++ u32 next
  | .fdById id next flags => u32 id ++ u32 next ++ u32 flags
  | .freeze fd => u32 fd
  | .batch _ b => b.encode

def Attr.unionBytes (a : Attr) : Bytes := a.encode ++ List.replicate (168 - a.extent) 0

/-- Short records are zero-extended. Internal padding is ignored. Require
zero bytes after the command extent and stay within the pinned union size. -/
def Attr.decode (cmd : UInt32) (bs : Bytes) : Option Attr := do
  let w := read32 bs
  let q := read64 bs
  let elem : Elem := ⟨w 0, q 8, q 16, q 24⟩
  let a ← match cmd.toNat with
    | 0 => some (.create {
        fields := ⟨w 0, w 4, w 8, w 12, w 16⟩, innerMapFd := w 20, numaNode := w 24,
        name := Vector.ofFn fun i => ((bs.drop 28).take 16)[i.val]?.getD 0,
        ifindex := w 44, btfFd := w 48, keyId := w 52, valueId := w 56,
        vmlinuxValueId := w 60, mapExtra := q 64, valueTypeBtfObjFd := (w 72).toInt32,
        mapTokenFd := (w 76).toInt32, exclProgHash := q 80, exclProgHashSize := w 88 } : Attr)
    | 1 => some (.lookup elem)
    | 2 => some (.update elem)
    | 3 => some (.delete (w 0) (q 8))
    | 4 => some (.nextKey (w 0) (q 8) (q 16))
    | 12 => some (.nextId (w 0) (w 4))
    | 14 => some (.fdById (w 0) (w 4) (w 8))
    | 21 => some (.lookupDelete elem)
    | 22 => some (.freeze (w 0))
    | n => do
      if n < 24 then none else
      let op ← ([.lookup, .lookupDelete, .update, .delete] : List BatchOp)[n - 24]?
      return .batch op ⟨q 0, q 8, q 16, q 24, w 32, w 36, q 40, q 48⟩
  if bs.length > 168 || (bs.drop a.extent).any (· != 0) then none else some a

end Silmaril.Machine.BPF.Maps

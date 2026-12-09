module

public import Init

/-! Linux v6.18 map kinds and two independent object-file declaration profiles.
See `docs/projects/bpf/Maps.md` for the boundary with ELF and BTF. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Maps

/-- Distinct values of `enum bpf_map_type` in UAPI order. The deprecated
storage names have aliases with the same numeric values (19 and 21). -/
inductive MapType where
  | unspec | hash | array | progArray | perfEventArray | percpuHash | percpuArray
  | stackTrace | cgroupArray | lruHash | lruPercpuHash | lpmTrie | arrayOfMaps
  | hashOfMaps | devmap | sockmap | cpumap | xskmap | sockhash
  | cgroupStorageDeprecated | reuseportSockarray | percpuCgroupStorageDeprecated
  | queue | stack | skStorage | devmapHash | structOps | ringbuf | inodeStorage
  | taskStorage | bloomFilter | userRingbuf | cgrpStorage | arena
  deriving DecidableEq, Repr

def MapType.code (t : MapType) : UInt32 := t.ctorIdx.toUInt32

def MapType.ofCode (n : UInt32) : Option MapType :=
  ([.unspec, .hash, .array, .progArray, .perfEventArray, .percpuHash, .percpuArray,
    .stackTrace, .cgroupArray, .lruHash, .lruPercpuHash, .lpmTrie, .arrayOfMaps,
    .hashOfMaps, .devmap, .sockmap, .cpumap, .xskmap, .sockhash,
    .cgroupStorageDeprecated, .reuseportSockarray, .percpuCgroupStorageDeprecated,
    .queue, .stack, .skStorage, .devmapHash, .structOps, .ringbuf, .inodeStorage,
    .taskStorage, .bloomFilter, .userRingbuf, .cgrpStorage, .arena] : List MapType)[n.toNat]?

/-- Shared creation parameters. Decoding a declaration does not validate creation. -/
structure Spec where
  kind : MapType
  keySize : UInt32
  valueSize : UInt32
  maxEntries : UInt32
  flags : UInt32 := 0
  deriving DecidableEq, Repr

/-- Five unsigned ints in the historical libbpf `maps` section. -/
structure Legacy where
  mapType : UInt32
  keySize : UInt32
  valueSize : UInt32
  maxEntries : UInt32
  mapFlags : UInt32
  deriving DecidableEq, Repr

def Legacy.spec (d : Legacy) : Option Spec := do
  let t ← MapType.ofCode d.mapType
  if t == .unspec then none else some ⟨t, d.keySize, d.valueSize, d.maxEntries, d.mapFlags⟩

namespace Btf

/-- Resolved view of a member type. For `key` and `value`, collapse the
pointee to its original type ID and resolved byte size. For `values`, keep
the ID of the inner struct. Enum entries carry their widened values. -/
inductive Shape where
  | ptr (target : Shape)
  | array (count : UInt32) (element : Shape)
  | int
  | object (id size : UInt32)
  | structRef (id : UInt32)
  | funcProto
  | enumeration (values : List UInt64)
  | other
  deriving Repr

structure Member where
  name : String
  shape : Shape
  deriving Repr

def uint (n : UInt32) : Shape := .ptr (.array n .int)
def typed (id size : UInt32) : Shape := .ptr (.object id size)
def values (innerId : UInt32) : Shape := .array 0 (.ptr (.structRef innerId))
def ulong (n : UInt64) : Shape := .enumeration [n]

/-- libbpf reads the array bound, not the size or identity of its element. -/
def readUint : Shape → Option UInt32
  | .ptr (.array n _) => some n
  | _ => none

def readUlong : Shape → Option UInt64
  | .enumeration [n] => some n
  | t => (readUint t).map UInt32.toUInt64

structure Decl where
  spec : Spec
  keyId : UInt32 := 0
  valueId : UInt32 := 0
  numaNode : UInt32 := 0
  mapExtra : UInt64 := 0
  pinByName : Bool := false
  deriving DecidableEq, Repr

structure MapDecl where
  outer : Decl
  inner : Option Decl := none
  deriving DecidableEq, Repr

/-- The resolver supplies members in declaration order. It can reject an
unresolved or non-struct ID. No recursion through arbitrary type graphs. -/
abbrev Structs := UInt32 → Option (List Member)

def readSized (oldSize oldId : UInt32) (isTyped : Bool) (s : Shape) :
    Option (UInt32 × UInt32) := do
  let (size, id) ← if isTyped then
    match s with
    | .ptr (.object id size) => if id == 0 then none else some (size, id)
    | _ => none
  else (readUint s).map fun n => (n, oldId)
  if oldSize != 0 && oldSize != size then none else some (size, id)

def readMember (inner : Bool) (d : Decl) (m : Member) : Option Decl := do
  let s := m.shape
  match m.name with
  | "type" =>
    let t ← MapType.ofCode (← readUint s)
    return { d with spec.kind := t }
  | "max_entries" => return { d with spec.maxEntries := ← readUint s }
  | "map_flags" => return { d with spec.flags := ← readUint s }
  | "numa_node" => return { d with numaNode := ← readUint s }
  | "map_extra" => return { d with mapExtra := ← readUlong s }
  | "pinning" =>
    let n ← readUint s
    if inner || n > 1 then none else return { d with pinByName := n == 1 }
  | "key" | "key_size" =>
    let (n, id) ← readSized d.spec.keySize d.keyId (m.name == "key") s
    return { d with spec.keySize := n, keyId := id }
  | "value" | "value_size" =>
    let (n, id) ← readSized d.spec.valueSize d.valueId (m.name == "value") s
    return { d with spec.valueSize := n, valueId := id }
  | _ => none

/-- Strict profile with unique C member names and a known, specified kind. -/
def readDecl (inner : Bool) (members : List Member) : Option Decl := do
  if !(members.map Member.name).Nodup then none else
  let d ← members.foldlM (readMember inner) { spec := ⟨.unspec, 0, 0, 0, 0⟩ }
  if d.spec.kind == .unspec then none else some d

/-- Only a final flexible array of pointers can introduce inner maps or
program initializers. Four is the userspace FD width, not the pointer width. -/
def parse (resolve : Structs) (members : List Member) : Option MapDecl := do
  match members.getLast? with
  | some ⟨"values", s⟩ =>
    let d ← readDecl false members.dropLast
    if d.spec.valueSize != 0 && d.spec.valueSize != 4 then none else
    let outer := { d with spec.valueSize := 4 }
    match d.spec.kind, s with
    | .arrayOfMaps, .array 0 (.ptr (.structRef id))
    | .hashOfMaps, .array 0 (.ptr (.structRef id)) =>
      let inner ← readDecl true (← resolve id)
      return ⟨outer, some inner⟩
    | .progArray, .array 0 (.ptr .funcProto) => return ⟨outer, none⟩
    | _, _ => none
  | _ => return ⟨← readDecl false members, none⟩

/-- The conventional typed map with no loader-only attributes. -/
def typedMembers (s : Spec) (keyId valueId : UInt32) : List Member :=
  [⟨"type", uint s.kind.code⟩, ⟨"max_entries", uint s.maxEntries⟩,
   ⟨"map_flags", uint s.flags⟩, ⟨"key", typed keyId s.keySize⟩,
   ⟨"value", typed valueId s.valueSize⟩]

/-- Size-only form. Scalar parameters are encoded in array lengths. -/
def sizedMembers (s : Spec) : List Member :=
  [⟨"type", uint s.kind.code⟩, ⟨"key_size", uint s.keySize⟩,
   ⟨"value_size", uint s.valueSize⟩, ⟨"max_entries", uint s.maxEntries⟩,
   ⟨"map_flags", uint s.flags⟩]

end Btf
end Silmaril.Machine.BPF.Maps

module

public import Silmaril.Machine.BPF.Maps.Defs

/-! Sequential Linux v6.18 profiles. See SpecialMaps.md for platform and resource assumptions. -/

@[expose] public section

namespace Silmaril.Machine.BPF.SpecialMaps

open Maps (Spec MapType Create)


inductive Family where
  | lru | trie | bloom | ring | trace | refs | localStore | attached | ops | arena
  deriving DecidableEq, Repr

/-- UNSPEC and the eight kinds handled by Maps are deliberately excluded. -/
def family : MapType → Option Family
  | .lruHash | .lruPercpuHash => some .lru
  | .lpmTrie => some .trie
  | .bloomFilter => some .bloom
  | .ringbuf | .userRingbuf => some .ring
  | .stackTrace => some .trace
  | .progArray | .perfEventArray | .cgroupArray | .devmap | .devmapHash | .cpumap
  | .xskmap | .sockmap | .sockhash | .reuseportSockarray => some .refs
  | .skStorage | .taskStorage | .inodeStorage | .cgrpStorage => some .localStore
  | .cgroupStorageDeprecated | .percpuCgroupStorageDeprecated => some .attached
  | .structOps => some .ops
  | .arena => some .arena
  | _ => none

inductive Error where
  | common (e : Maps.Error)
  | busy | inProgress | again | noMem | noDevice | noSpace | range | overflow | opNotSupp
  deriving DecidableEq, Repr

def Error.status : Error → Option Int
  | .common e => e.status
  | .busy => some (-16)
  | .inProgress => some (-115)
  | .again => some (-11)
  | .noMem => some (-12)
  | .noDevice => some (-19)
  | .noSpace => some (-28)
  | .range => some (-34)
  | .overflow => some (-75)
  | .opNotSupp => some (-95)

abbrev Result := Except Error

def fromMaps {α : Type} : Maps.Result α → Result α
  | .ok x => .ok x
  | .error e => .error (.common e)

def pow2Ceil (n : Nat) : Nat :=
  if n ≤ 1 then 1 else 2 ^ ((n-1).log2 + 1)

def fdArray (t : MapType) : Bool :=
  t == .progArray || t == .perfEventArray || t == .cgroupArray

/-- Check a restricted set of create attributes on LE LP64 with 4096-byte
pages. BTF IDs and object compatibility are validated externally. -/
def checkCreate (c : Create) : Result (Spec × Family) := do
  let some s := c.fields.spec | throw (.common .outside)
  let some f := family s.kind | throw (.common .outside)
  let k := s.keySize.toNat
  let v := s.valueSize.toNat
  let n := s.maxEntries.toNat
  let a := s.flags
  if c.innerMapFd != 0 || ({ c with mapExtra := 0, vmlinuxValueId := 0 } : Create).hasExtensions
      || (f != .ops && c.vmlinuxValueId != 0) then throw (.common .outside)
  if f != .bloom && f != .arena && c.mapExtra != 0 then throw (.common .invalid)
  let required : UInt32 := match f with
    | .trie | .localStore => 1
    | .arena => 1024
    | _ => 0
  if a &&& required != required then throw (.common .invalid)
  if f == .lru && a == 1 then throw (.common .notSupp)
  if a != required && !(f == .bloom && a == 64) &&
      !(f == .trace && a == 32) && !(f == .ops && a == 8192) &&
      !(s.kind == .perfEventArray && a == 2048) then throw (.common .outside)
  let shape := match f with
    | .lru => k > 0 && v > 0 && n > 0
    | .trie => k ≥ 5 && k ≤ 260 && v > 0 && n > 0
    | .bloom => k == 0 && v > 0 && n > 0 && c.mapExtra < 16
    | .ring => k == 0 && v == 0 && n % 4096 == 0 && n == pow2Ceil n
    | .trace => k == 4 && n > 0 && v > 0 && v % (if a == 32 then 32 else 8) == 0
    | .refs =>
      let keyOk := if s.kind == .sockhash then k != 0 else k == 4
      keyOk && n > 0 && (v == 4 || (v == 8 && !fdArray s.kind && s.kind != .xskmap))
    | .localStore => k == 4 && v > 0 && n == 0 && c.keyId != 0 && c.valueId != 0
    | .attached => (k == 8 || k == 16) && v > 0 && n == 0
    | .ops => k == 4 && n == 1 && v > 0 && c.vmlinuxValueId != 0
    | .arena => k == 0 && v == 0 && n > 0 && c.mapExtra.toNat % 4096 == 0
  if !shape then throw (.common .invalid)
  if s.kind == .devmapHash && n > 2^31 then throw (.common .invalid)
  if (f == .trace && n > 2^31) ||
      (s.kind == .sockhash && k > 512) then throw (.common .tooBig)
  if f == .arena then
    if n * 4096 > 2^32 then throw (.common .tooBig)
    if c.mapExtra.toNat % 2^32 + n * 4096 > 2^32 then throw .range
  return (s, f)

end Silmaril.Machine.BPF.SpecialMaps

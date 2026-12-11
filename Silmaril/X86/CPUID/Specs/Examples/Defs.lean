module

public import Silmaril.X86.CPUID.Specs.Defs

/-! Synthetic tables witnessing the selected profile fields. These tables
are deliberately sparse and are not processor dumps. -/

@[expose] public section
namespace Silmaril.X86.CPUID.Specs.Examples

def maxima : Maxima := ⟨0xd, some 0x80000008⟩

def policy : QueryPolicy where
  subleaves l :=
    if l == 4 then .upTo 3
    else if l == 7 then .upTo 0
    else if l == 0xb then .upTo 1
    else if l == 0xd then .sparse [0, 1, 3]
    else if l ≤ 1 || highBit l then .ignored
    else .absent

/-- Split 32 KiB L1 caches and a unified 256 KiB L2, followed by a terminator.
The line size is 64 bytes, with 8 ways and one partition. -/
def cacheTable (i : UInt32) : CPUIDWords :=
  match i.toNat with
  | 0 => ⟨0x21, 0x01c0003f, 63, 0⟩
  | 1 => ⟨0x22, 0x01c0003f, 63, 0⟩
  | 2 => ⟨0x43, 0x01c0003f, 511, 0⟩
  | _ => zeroWords

def table (noTSX : Bool) : Oracle := fun q =>
  match q.leaf.toNat with
  | 0 => Leaf0.toWords ⟨0xd, .genuineIntel⟩
  | 1 => ⟨if noTSX then 0x306c1 else 0x306c4, 0, 0x10000001, 0x06000203⟩
  | 4 => cacheTable q.subleaf
  | 7 => ⟨0, if noTSX then 0x20 else 0x830, 0, 0⟩
  | 0xb => if q.subleaf == 0 then ⟨1, 2, 0x100, 0⟩ else ⟨3, 8, 0x201, 0⟩
  | 0x80000000 => ⟨0x80000008, 0, 0, 0⟩
  | 0x80000001 => ⟨0, 0, 0, 0x00100000⟩
  | 0x80000002 => ⟨0x65746e49, 0x6f43206c, 0x50206572, 0x65636f72⟩
  | 0x80000003 => ⟨0x726f7373, 0x61482820, 0x6c657773, if noTSX then 0x6e202c6c else 0x296c⟩
  | 0x80000004 => if noTSX then ⟨0x5354206f, 0x2958, 0, 0⟩ else zeroWords
  | _ => zeroWords

def cpu (noTSX : Bool) : CPUIDImplementation := ⟨policy.complete maxima (table noTSX)⟩

def msrs (value : UInt64) : MSRState := fun r => if r == tsxCtrl then some value else none

def extraction : Extraction := { policy, platform := ⟨"Haswell", 16⟩ }

def info : CpuInfo :=
  ⟨"GenuineIntel", "Intel Core Processor (Haswell, no TSX)", "Haswell",
    4, 8, 16, some 32, some 32, some 256, some 0⟩

namespace Maxval

/-- Synthetic snapshots for the selected Goldmont fields only. -/
def enumeration : QueryPolicy where
  subleaves l := if l == 4 then .upTo 3 else if l == 7 then .upTo 0 else .ignored

def state (on : Bool) : MSRState :=
  fun addr => if addr == GoldmontMaxval.miscEnable then some (if on then 0x400000 else 0) else none

def bounds : Maxima := ⟨2, some 0x80000001⟩

def descriptors : CPUIDWords := ⟨1, 0, 0, 0⟩

def capped : Oracle := fun q =>
  if enumeration.inRange bounds q.leaf then
    match q.leaf.toNat with
    | 0 => Leaf0.toWords ⟨2, .genuineIntel⟩
    | 1 => ⟨0x506c9, 0, 0, 0⟩
    | 0x80000000 => ⟨0x80000001, 0, 0, 0⟩
    | 0x80000001 => ⟨0, 0, 0, 0x100000⟩
    | _ => descriptors
  else descriptors

def fallback (q : CPUIDQuery) : Fallback :=
  if enumeration.inRange bounds q.leaf then .unspecified else .alias ⟨2, 0⟩

def unrestricted : Oracle := fun q =>
  match q.leaf.toNat with
  | 0 => Leaf0.toWords ⟨7, .genuineIntel⟩
  | 4 => cacheTable q.subleaf
  | 7 => zeroWords
  | _ => capped q

end Maxval
end Silmaril.X86.CPUID.Specs.Examples

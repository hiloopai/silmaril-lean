module

public import Silmaril.X86.CPUID.Specs.Sets.Defs

/-! The ten public data fields of Rust cpuid 0.1.1 and their inverse images
under a chosen, possibly partial, extraction procedure. -/

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

structure CpuInfo where
  vendor : String
  brand : String
  codename : String
  num_cores : Int32
  num_logical_cpus : Int32
  total_logical_cpus : Int32
  l1_data_cache : Option Int32
  l1_instruction_cache : Option Int32
  l2_cache : Option Int32
  l3_cache : Option Int32
  deriving DecidableEq, Repr

inductive CacheSlot where
  | l1Data | l1Instruction | l2 | l3
  deriving DecidableEq, Repr

def CpuInfo.cache (x : CpuInfo) : CacheSlot → Option Int32
  | .l1Data => x.l1_data_cache
  | .l1Instruction => x.l1_instruction_cache
  | .l2 => x.l2_cache
  | .l3 => x.l3_cache

def CpuInfo.withoutCaches (x : CpuInfo) : CpuInfo :=
  { x with l1_data_cache := none, l1_instruction_cache := none,
           l2_cache := none, l3_cache := none }

/-- Every non-cache field must match. An unknown cache in the request
accepts any observation, including a known absence (some 0). -/
instance : LE CpuInfo := ⟨fun actual request =>
  actual.withoutCaches = request.withoutCaches ∧
    ∀ k, request.cache k ≠ none → actual.cache k = request.cache k⟩

/-- Inputs from a model database and the operating system, respectively. -/
structure PlatformInfo where
  codename : String
  totalLogical : Int32

namespace Decode

def bytes (w : UInt32) : List Nat :=
  [w.toNat % 256, (w.toNat >>> 8) % 256, (w.toNat >>> 16) % 256, w.toNat >>> 24]

/-- NUL-terminated ASCII. Spaces are preserved. Non-ASCII before NUL
fails extraction without imposing restrictions on raw CPUID words. -/
def ascii? (ws : List UInt32) : Option String :=
  let bs := (ws.flatMap bytes).takeWhile (· != 0)
  if bs.all (· < 128) then some (String.ofList (bs.map Char.ofNat)) else none

def vendor? (p : QueryPolicy) (c : Oracle) : Option String := do
  let w ← p.read? c ⟨0, 0⟩
  ascii? [w.ebx, w.edx, w.ecx]

def brand? (p : QueryPolicy) (c : Oracle) : Option String := do
  let a ← p.read? c ⟨0x80000002, 0⟩
  let b ← p.read? c ⟨0x80000003, 0⟩
  let d ← p.read? c ⟨0x80000004, 0⟩
  ascii? ([a, b, d].flatMap fun w => [w.eax, w.ebx, w.ecx, w.edx])

/-- Uniform two-level leaf B model. The EBX counts describe the enumerated
configuration and need not equal the number of CPUs online. -/
def topology? (p : QueryPolicy) (c : Oracle) : Option (Int32 × Int32) := do
  let smt ← p.read? c ⟨0xb, 0⟩
  let core ← p.read? c ⟨0xb, 1⟩
  let threads := smt.ebx.toNat % 65536
  let logical := core.ebx.toNat % 65536
  guard (smt.ecx.toNat % 65536 == 0x100 && core.ecx.toNat % 65536 == 0x201)
  guard (threads != 0 && logical != 0 && logical % threads == 0)
  return (Int32.ofNat (logical / threads), Int32.ofNat logical)

/-- Leaf 4 geometry in bytes. Widen before multiplication and increment. -/
def cacheBytes (w : CPUIDWords) : Nat :=
  let b := w.ebx.toNat
  (1 + b % 4096) * (1 + (b >>> 12) % 1024) * (1 + (b >>> 22)) * (1 + w.ecx.toNat)

def cacheKiB? (w : CPUIDWords) : Option Int32 :=
  let n := cacheBytes w
  if n % 1024 == 0 && n / 1024 < 2^31 then some (Int32.ofNat (n / 1024)) else none

/-- Accept split L1 and unified L2/L3. Other layouts need another decoder. -/
def slot? (w : CPUIDWords) : Option CacheSlot :=
  match (w.eax.toNat >>> 5) % 8, w.eax.toNat % 32 with
  | 1, 1 => some .l1Data
  | 1, 2 => some .l1Instruction
  | 2, 3 => some .l2
  | 3, 3 => some .l3
  | _, _ => none

/-- Only a complete scan with a null-type terminator can establish absence.
Fuel counts reads, including the terminator. -/
def scanCaches (p : QueryPolicy) (c : Oracle) (i : Nat) : Nat → Option (List (CacheSlot × Int32))
  | 0 => none
  | fuel + 1 => do
    guard (i < 2^32)
    let w ← p.read? c ⟨4, UInt32.ofNat i⟩
    if w.eax.toNat % 32 == 0 then return []
    let k ← slot? w
    let n ← cacheKiB? w
    let rest ← scanCaches p c (i + 1) fuel
    guard (!rest.any (fun pair => pair.1 == k))
    return (k, n) :: rest

/-- A missing or unusable table leaves the caches unknown. An empty
enumeration is treated conservatively as missing. -/
def cacheSize (table : Option (List (CacheSlot × Int32))) (k : CacheSlot) : Option Int32 :=
  match table with
  | none | some [] => none
  | some xs => some ((xs.lookup k).getD 0)

def cpuInfo? (fuel : Nat) (p : QueryPolicy) (platform : PlatformInfo) (c : Oracle) :
    Option CpuInfo := do
  let vendor ← vendor? p c
  let brand ← brand? p c
  let (cores, logical) ← topology? p c
  let caches := scanCaches p c 0 fuel
  return ⟨vendor, brand, platform.codename, cores, logical, platform.totalLogical,
    cacheSize caches .l1Data, cacheSize caches .l1Instruction,
    cacheSize caches .l2, cacheSize caches .l3⟩

end Decode

structure Extraction where
  policy : QueryPolicy
  platform : PlatformInfo
  decode : QueryPolicy → PlatformInfo → Oracle → Option CpuInfo := Decode.cpuInfo? 16

def Extraction.run (e : Extraction) (c : Oracle) : Option CpuInfo :=
  e.decode e.policy e.platform c

/-- A general partial specification, e.g. a predicate on just one field.
Failure to extract is distinct from extracting an unknown cache size. -/
def Extraction.matching (e : Extraction) (P : CpuInfo → Prop) : BundleSpec :=
  fun c => ∃ x, e.run c = some x ∧ P x

def CpuInfo.indicated (x : CpuInfo) (e : Extraction) : BundleSpec :=
  fun c => e.run c = some x

def CpuInfo.compatible (x : CpuInfo) (e : Extraction) : BundleSpec :=
  e.matching (· ≤ x)

instance : ProvidesSpec CpuInfo Extraction := ⟨CpuInfo.compatible⟩

end Silmaril.X86.CPUID.Specs

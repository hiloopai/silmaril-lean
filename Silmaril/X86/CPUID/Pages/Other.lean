module

public import Silmaril.X86.CPUID.Pages.Leaf0
public import Silmaril.X86.CPUID.Pages.Intel
public import Silmaril.X86.CPUID.Pages.AMD

/-! # Lossless CPUID data indexed by both input words

Interpretation is optional. The codec is total even for unknown functions,
unlisted subfunctions, terminators and nonzero reserved bits.
-/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

/-- Common lossless conversion interface for a typed CPUID page. -/
class WordCodec (α : Type) where
  toWords : α → CPUIDWords
  ofWords : CPUIDWords → α
  of_to : ∀ x, ofWords (toWords x) = x
  to_of : ∀ w, toWords (ofWords w) = w

namespace WordCodec

def encode {α : Type} [WordCodec α] (x : α) : CPUIDWords := WordCodec.toWords x
def decode {α : Type} [WordCodec α] (w : CPUIDWords) : α := WordCodec.ofWords w

@[simp] theorem decode_encode {α : Type} [WordCodec α] (x : α) : decode (encode x) = x :=
  WordCodec.of_to x

@[simp] theorem encode_decode {α : Type} [WordCodec α] (w : CPUIDWords) :
    encode (decode w : α) = w := WordCodec.to_of (α := α) w

end WordCodec

instance : WordCodec Leaf0Page where
  toWords := Leaf0Page.toWords
  ofWords := Leaf0Page.ofWords
  of_to := Leaf0Page.of_to
  to_of := Leaf0Page.to_of

instance : WordCodec Leaf1Page where
  toWords := Leaf1Page.toWords
  ofWords := Leaf1Page.ofWords
  of_to := Leaf1Page.of_to
  to_of := Leaf1Page.to_of

/-- The index records the exact inputs, even when the architecture ignores ECX. -/
structure Data (q : CPUIDQuery) where
  words : CPUIDWords
  deriving DecidableEq, Repr

/-- A named type for each function and subfunction, e.g. `PageId.At .xsave 1`. -/
abbrev PageId.At (id : PageId) (n : UInt32 := 0) := Data (id.query n)

def decode (q : CPUIDQuery) (w : CPUIDWords) : Data q := ⟨w⟩
def encode {q : CPUIDQuery} (x : Data q) : CPUIDWords := x.words

@[simp] theorem encode_decode (q : CPUIDQuery) (w : CPUIDWords) : encode (decode q w) = w := rfl
@[simp] theorem decode_encode {q : CPUIDQuery} (x : Data q) : decode q (encode x) = x := rfl

instance (q : CPUIDQuery) : WordCodec (Data q) where
  toWords := encode
  ofWords := decode q
  of_to := decode_encode
  to_of := encode_decode q

namespace Data

variable {q : CPUIDQuery}

def query (_ : Data q) : CPUIDQuery := q

@[simp] theorem query_decode (w : CPUIDWords) : (decode q w).query = q := rfl

/-- A profile chooses a specification, without deciding whether the query is supported. -/
def schema? (x : Data q) (profile : Profile) : Option Schema := do
  let id ← PageId.ofQuery q
  match profile with
  | .intel => Intel.schema? id q.subleaf.toNat x.words
  | .amd => AMD.schema? id q.subleaf.toNat x.words

def lookup? (x : Data q) (profile : Profile) (name : String) : Option Field :=
  (x.schema? profile).bind (·.lookup name)

/-- Encoded unsigned value. Unknown names and unknown layouts return none. -/
def field? (x : Data q) (profile : Profile) (name : String) : Option UInt32 :=
  (x.lookup? profile name).map (·.get x.words)

/-- Read any bit, regardless of whether a profile gives it a name. -/
def bit (x : Data q) (o : OutputWord) (i : Fin 32) : Bool :=
  Bitfield.Native.test (o.get x.words) i

theorem bit_eq (x : Data q) (o : OutputWord) (i : Fin 32) :
    x.bit o i = (o.get x.words).toNat.testBit i.val :=
  Bitfield.Native.test_eq _ _

/-- A one-bit selector. A missing or multi-bit field is different from a clear bit. -/
def flag? (x : Data q) (profile : Profile) (name : String) : Option Bool := do
  let f ← x.lookup? profile name
  if f.size == 1 then
    some (x.bit f.output (Bitfield.Native.start f.slice))
  else none

theorem flag_of_lookup (x : Data q) (p : Profile) (name : String) (f : Field)
    (h : x.lookup? p name = some f) (hs : f.size = 1) :
    x.flag? p name = some (x.bit f.output (Bitfield.Native.start f.slice)) := by
  simp [flag?, h, hs]

def role? (x : Data q) (profile : Profile) (o : Output) (i : Fin 32) : Option Bitfield.Role :=
  (x.schema? profile).map (·.role o i)

theorem field_of_lookup (x : Data q) (p : Profile) (name : String) (f : Field)
    (h : x.lookup? p name = some f) : x.field? p name = some (f.get x.words) := by
  simp [field?, h]

theorem field_of_no_layout (x : Data q) (p : Profile) (name : String)
    (h : x.schema? p = none) : x.field? p name = none := by
  simp [field?, lookup?, h]

/-- Local null records. A hole in 18H does not terminate the enumeration.
    Absence of a marker does not establish validity on a particular machine. -/
inductive NullRecord where
  | terminator | hole
  deriving DecidableEq, Repr

def nullRecord? (x : Data q) (profile : Profile) : Option NullRecord := do
  let _ ← x.schema? profile
  let id ← PageId.ofQuery q
  let w := x.words
  match id with
  | .deterministicCache | .amdDeterministicCache =>
    if w.eax &&& 31 == 0 then some .terminator else none
  | .topology | .topologyV2 =>
    if w.ebx &&& 0xffff == 0 || w.ecx &&& 0xff00 == 0 then some .terminator else none
  | .amdTopologyV2 =>
    if w.ecx &&& 0xff00 == 0 then some .terminator else none
  | .sgx =>
    if q.subleaf ≥ 2 && w.eax &&& 15 == 0 then some .terminator else none
  | .pconfig =>
    if w.eax &&& 0xfff == 0 then some .terminator else none
  | .deterministicAddressTranslation =>
    if q.subleaf != 0 && w.edx &&& 31 == 0 then some .hole else none
  | _ => none

/-- No narrowing at 2^32 sets. AMD's set count is defined only for
    set-associative caches. Type zero and unassigned types have no geometry. -/
def cacheBytes? (x : Data q) (profile : Profile) : Option Nat := do
  let kind ← x.field? profile "cacheType"
  if kind < 1 || kind > 3 then none
  else if profile == .amd && x.flag? profile "fullyAssociative" == some true then none
  else
    let line ← x.field? profile "lineBytesMinusOne"
    let partitions ← x.field? profile "partitionsMinusOne"
    let ways ← x.field? profile "waysMinusOne"
    let sets ← x.field? profile "setsMinusOne"
    return (line.toNat + 1) * (partitions.toNat + 1) * (ways.toNat + 1) * (sets.toNat + 1)

/-- Typed conversions for input functions that ignore ECX. -/
def leaf0 {n : UInt32} (x : PageId.At .maximumBasic n) : Leaf0Page :=
  Leaf0Page.ofWords x.words

def leaf1 {n : UInt32} (x : PageId.At .versionInfo n) : Leaf1Page :=
  Leaf1Page.ofWords x.words

@[simp] theorem leaf0_words {n : UInt32} (x : PageId.At .maximumBasic n) :
    (leaf0 x).toWords = x.words := Leaf0Page.to_of _

@[simp] theorem leaf1_words {n : UInt32} (x : PageId.At .versionInfo n) :
    (leaf1 x).toWords = x.words := rfl

/-- EBX bit 5 is AVX2 only for subleaf zero. -/
def avx2 (x : PageId.At .structuredFeatures 0) : Bool := Bitfield.Native.test x.words.ebx 5

/-- 0DH.0, supported user-state bits in EDX:EAX. -/
def xcr0 (x : PageId.At .xsave 0) : UInt64 := uint64OfWords x.words.eax x.words.edx

/-- 0DH.1, supervisor-state bits in EDX:ECX. The surveyed high half is reserved. -/
def xss (x : PageId.At .xsave 1) : UInt64 := uint64OfWords x.words.ecx x.words.edx

/-- Exact TSC frequency as numerator and denominator in Hz, when enumerated. -/
def tscHz? {n : UInt32} (x : PageId.At .timing n) : Option (Nat × Nat) :=
  let w := x.words
  if w.eax == 0 || w.ebx == 0 || w.ecx == 0 then none
  else some (w.ecx.toNat * w.ebx.toNat, w.eax.toNat)

/-- Descriptor codes, excluding AL, invalid registers and null padding. -/
def descriptorBytes {n : UInt32} (x : PageId.At .legacyCacheDescriptors n) : List UInt8 :=
  let valid := fun (w : UInt32) => if w.toBitVec.getLsbD 31 then [] else wordBytes w
  let w := x.words
  ((valid w.eax).drop 1 ++ valid w.ebx ++ valid w.ecx ++ valid w.edx).filter (· != 0)

/-- Every byte, including NUL and non-text bytes, in EAX/EBX/ECX/EDX order. -/
def bytes (x : Data q) : List UInt8 :=
  let w := x.words
  wordBytes w.eax ++ wordBytes w.ebx ++ wordBytes w.ecx ++ wordBytes w.edx

def brandBytes {i j k : UInt32}
    (a : PageId.At .brandString0 i) (b : PageId.At .brandString1 j)
    (c : PageId.At .brandString2 k) : List UInt8 :=
  a.bytes ++ b.bytes ++ c.bytes

@[simp] theorem bytes_length (x : Data q) : x.bytes.length = 16 := rfl
@[simp] theorem brandBytes_length {i j k : UInt32}
    (a : PageId.At .brandString0 i) (b : PageId.At .brandString1 j)
    (c : PageId.At .brandString2 k) : (brandBytes a b c).length = 48 := rfl

end Data
end Silmaril.X86.CPUID.Pages

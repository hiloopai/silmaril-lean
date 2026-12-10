module

public import Silmaril.X86.Basic
public import Silmaril.X86.Ext.Wire.Semantics

/-!
# A bounded abstract-data interface for x86 register state and CPUID.

This module deliberately separates raw register observations from their interpretation.
The register-file API is structural; `CPUIDLawful` is the place where a concrete machine
may add architectural side conditions.  The slice covers CPUID leaves 0 and 1 only.
-/

@[expose] public section

namespace Silmaril.X86.CPUID

/-- The named register views used by this first register-set slice. -/
inductive Register where
  | rax | rbx | rcx | rdx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  | eax | ebx | ecx | edx
  | rip | rspPtr | rbpPtr | rsiPtr | rdiPtr
  | cs | ds | es | fs | gs | ss
  deriving DecidableEq, Repr

/-- Named register sets.  `contains` is intentionally explicit so set unions and
subsets can be added without changing the register names or register-file carrier. -/
inductive RegisterSet where
  | gpr64 | gpr32 | pointers | segments | general | all
  | cpuid0 | cpuid1 | union (left right : RegisterSet)
  deriving DecidableEq, Repr

def RegisterSet.contains : RegisterSet → Register → Bool
  | .gpr64, .rax | .gpr64, .rbx | .gpr64, .rcx | .gpr64, .rdx
  | .gpr64, .rsp | .gpr64, .rbp | .gpr64, .rsi | .gpr64, .rdi
  | .gpr64, .r8 | .gpr64, .r9 | .gpr64, .r10 | .gpr64, .r11
  | .gpr64, .r12 | .gpr64, .r13 | .gpr64, .r14 | .gpr64, .r15 => true
  | .gpr32, .eax | .gpr32, .ebx | .gpr32, .ecx | .gpr32, .edx => true
  | .pointers, .rip | .pointers, .rspPtr | .pointers, .rbpPtr
  | .pointers, .rsiPtr | .pointers, .rdiPtr => true
  | .segments, .cs | .segments, .ds | .segments, .es
  | .segments, .fs | .segments, .gs | .segments, .ss => true
  | .all, _ => true
  | .cpuid0, .ebx | .cpuid0, .ecx | .cpuid0, .edx => true
  | .cpuid1, .eax | .cpuid1, .ebx | .cpuid1, .ecx | .cpuid1, .edx => true
  | .general, .rax | .general, .rbx | .general, .rcx | .general, .rdx
  | .general, .rsp | .general, .rbp | .general, .rsi | .general, .rdi
  | .general, .r8 | .general, .r9 | .general, .r10 | .general, .r11
  | .general, .r12 | .general, .r13 | .general, .r14 | .general, .r15
  | .general, .eax | .general, .ebx | .general, .ecx | .general, .edx => true
  | .union a b, r => RegisterSet.contains a r || RegisterSet.contains b r
  | _, _ => false

/-- Set inclusion and union are extensional over named registers. -/
def RegisterSet.Subset (a b : RegisterSet) : Prop :=
  ∀ r, a.contains r = true → b.contains r = true

def RegisterSet.includes (a b : RegisterSet) : RegisterSet := .union a b

theorem RegisterSet.subset_union_left (a b : RegisterSet) : a.Subset (a.includes b) := by
  intro r h
  change RegisterSet.contains a r || RegisterSet.contains b r = true
  rw [Bool.or_eq_true]
  exact Or.inl h

theorem RegisterSet.subset_union_right (a b : RegisterSet) : b.Subset (a.includes b) := by
  intro r h
  change RegisterSet.contains a r || RegisterSet.contains b r = true
  rw [Bool.or_eq_true]
  exact Or.inr h

/-- A raw register file. Values are kept at 64 bits; narrow views are projections.
The total carrier is deliberate: a view may select a subset while the implementation
retains additional architectural state. -/
structure RegisterFile where
  read : Register → UInt64
  deriving Inhabited

namespace RegisterFile

def empty : RegisterFile := ⟨fun _ => 0⟩
def write (f : RegisterFile) (r : Register) (v : UInt64) : RegisterFile :=
  ⟨fun q => if q = r then v else f.read q⟩
def read32 (f : RegisterFile) (r : Register) : UInt32 := UInt32.ofNat (f.read r).toNat

@[simp] theorem read_write_same (f : RegisterFile) (r : Register) (v : UInt64) :
    (f.write r v).read r = v := by simp [write]
@[simp] theorem read_write_other (f : RegisterFile) (r q : Register) (v : UInt64)
    (h : q ≠ r) : (f.write r v).read q = f.read q := by simp [write, h]

end RegisterFile

/-- A file implements a named set when it exposes every member of that set.
The file carries more state than any view, so subset views are always available. -/
class Implements (F : Type) (S : RegisterSet) where
  read : F → Register → UInt64
  member : ∀ (_f : F) (r : Register), S.contains r = true → True

instance (S : RegisterSet) : Implements RegisterFile S where
  read := RegisterFile.read
  member := fun _ _ _ => trivial

/-- A register-set view of a file. -/
def View (S : RegisterSet) (F : Type) [Implements F S] (f : F) : Register → UInt64 :=
  Implements.read (S := S) f

/-- A type is related to a named register set when its representation reads only that set. -/
class SimplyRepresented (α : Type) (S : RegisterSet) where
  repr : α → RegisterFile
  parse : RegisterFile → Option α
  /-- The representation is sound and complete for values it produces. -/
  parse_repr : ∀ x, parse (repr x) = some x

infix:50 " -|> " => SimplyRepresented

/-- A partial representation/parser pair, with the relation made explicit. -/
class PartialRepresentation (α : Type) (S : RegisterSet) extends SimplyRepresented α S where
  /-- A parser accepts exactly the representations produced by `repr`. -/
  repr_parse : ∀ f x, parse f = some x → repr x = f

/-- A total representation is a partial representation whose parser never fails. -/
class TotalRepresentation (α : Type) (S : RegisterSet) extends PartialRepresentation α S where
  parse_total : ∀ f, ∃ x, parse f = some x

/-- A parser/repr law can be used without confusing raw observations with lawfulness. -/
def RawObservation (_S : RegisterSet) := RegisterFile

def Interpretation (α : Type) (S : RegisterSet) [SimplyRepresented α S] : RegisterFile → Prop :=
  fun f => ∃ x, SimplyRepresented.parse (α := α) (S := S) f = some x

/-- Four canonical word-sized CPUID outputs in their architectural order. -/
structure CPUIDWords where
  eax : UInt32
  ebx : UInt32
  ecx : UInt32
  edx : UInt32
  deriving DecidableEq, Repr

/-- A CPUID input leaf. Unknown values remain representable rather than being rejected. -/
structure CPUIDLeaf where
  value : UInt32
  deriving DecidableEq, Repr

namespace CPUIDLeaf

def zero : CPUIDLeaf := ⟨0⟩
def one : CPUIDLeaf := ⟨1⟩
def extendedMaximum : CPUIDLeaf := ⟨0x80000000⟩
end CPUIDLeaf

/-- Leaf 0's raw 12-byte vendor payload, in EBX/EDX/ECX order. -/
structure VendorTriple where
  ebx : UInt32
  edx : UInt32
  ecx : UInt32
  deriving DecidableEq, Repr

namespace VendorTriple

def genuineIntel : VendorTriple := ⟨0x756e6547, 0x49656e69, 0x6c65746e⟩
def authenticAMD : VendorTriple := ⟨0x68747541, 0x69746e65, 0x444d4163⟩
def centaurHauls : VendorTriple := ⟨0x746e6543, 0x48727561, 0x736c7561⟩

def toWords (v : VendorTriple) : CPUIDWords := ⟨0, v.ebx, v.ecx, v.edx⟩
def ofWords (w : CPUIDWords) : VendorTriple := ⟨w.ebx, w.edx, w.ecx⟩

@[simp] theorem of_to (v : VendorTriple) : ofWords (toWords v) = v := by cases v; rfl
@[simp] theorem to_of (w : CPUIDWords) (h : w.eax = 0) : toWords (ofWords w) = w := by
  cases w with
  | mk eax ebx ecx edx => simp_all [toWords, ofWords]

instance : SimplyRepresented VendorTriple .cpuid0 where
  repr v := RegisterFile.empty
    |>.write .ebx (UInt64.ofNat v.ebx.toNat)
    |>.write .edx (UInt64.ofNat v.edx.toNat)
    |>.write .ecx (UInt64.ofNat v.ecx.toNat)
  parse f := some ⟨f.read32 .ebx, f.read32 .edx, f.read32 .ecx⟩
  parse_repr := by
    intro v
    cases v
    simp [RegisterFile.read32, RegisterFile.write]
end VendorTriple

/-- The complete raw leaf-0 result. The maximum leaf is separate from the vendor
triple, so vendor interpretation cannot erase EAX. -/
structure Leaf0 where
  maximum : UInt32
  vendor : VendorTriple
  deriving DecidableEq, Repr

namespace Leaf0

def toWords (x : Leaf0) : CPUIDWords :=
  ⟨x.maximum, x.vendor.ebx, x.vendor.ecx, x.vendor.edx⟩
def ofWords (w : CPUIDWords) : Leaf0 :=
  ⟨w.eax, ⟨w.ebx, w.edx, w.ecx⟩⟩
@[simp] theorem of_to (x : Leaf0) : ofWords (toWords x) = x := by cases x; rfl
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by cases w; rfl

end Leaf0

/-- The uninterpreted raw four-word result of leaf 1. -/
structure Leaf1 where
  eax : UInt32
  ebx : UInt32
  ecx : UInt32
  edx : UInt32
  deriving DecidableEq, Repr

namespace Leaf1

/-- Raw feature bits; interpretation is a separate named API. -/
def bit (x : UInt32) (n : Nat) : Bool := Nat.testBit x.toNat n

def stepping (x : Leaf1) : UInt32 := UInt32.ofNat (x.eax.toNat % 16)
def model (x : Leaf1) : UInt32 := UInt32.ofNat ((x.eax.toNat / 16) % 16)
def family (x : Leaf1) : UInt32 := UInt32.ofNat ((x.eax.toNat / 256) % 16)
def hasFpu (x : Leaf1) : Bool := bit x.edx 0
def hasVme (x : Leaf1) : Bool := bit x.edx 1
def hasApic (x : Leaf1) : Bool := bit x.edx 9
def hasSse (x : Leaf1) : Bool := bit x.edx 25
def hasSse2 (x : Leaf1) : Bool := bit x.edx 26
def hasSse3 (x : Leaf1) : Bool := bit x.ecx 0
def hasAvx (x : Leaf1) : Bool := bit x.ecx 28

/-- CPUID leaf 1 is represented by all four result registers. -/
def toWords (x : Leaf1) : CPUIDWords := ⟨x.eax, x.ebx, x.ecx, x.edx⟩
def ofWords (w : CPUIDWords) : Leaf1 := ⟨w.eax, w.ebx, w.ecx, w.edx⟩
@[simp] theorem of_to (x : Leaf1) : ofWords (toWords x) = x := by cases x; rfl
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := by cases w; rfl

instance : SimplyRepresented Leaf1 .cpuid1 where
  repr x := RegisterFile.empty
    |>.write .eax (UInt64.ofNat x.eax.toNat)
    |>.write .ebx (UInt64.ofNat x.ebx.toNat)
    |>.write .ecx (UInt64.ofNat x.ecx.toNat)
    |>.write .edx (UInt64.ofNat x.edx.toNat)
  parse f := some ⟨f.read32 .eax, f.read32 .ebx, f.read32 .ecx, f.read32 .edx⟩
  parse_repr := by
    intro x
    cases x
    simp [RegisterFile.read32, RegisterFile.write]
end Leaf1



/-- Conversion to the existing lossless wire reply type. -/
def CPUIDWords.toReply (w : CPUIDWords) : Silmaril.X86.Ext.Wire.CpuidReply :=
  ⟨w.eax.toBitVec, w.ebx.toBitVec, w.ecx.toBitVec, w.edx.toBitVec⟩

/-- Conversion from the existing lossless wire reply type. -/
def CPUIDWords.ofReply (r : Silmaril.X86.Ext.Wire.CpuidReply) : CPUIDWords :=
  ⟨UInt32.ofBitVec r.eax, UInt32.ofBitVec r.ebx, UInt32.ofBitVec r.ecx, UInt32.ofBitVec r.edx⟩

@[simp] theorem CPUIDWords.ofReply_toReply (w : CPUIDWords) :
    CPUIDWords.ofReply w.toReply = w := by
  cases w
  simp [CPUIDWords.toReply, CPUIDWords.ofReply]

@[simp] theorem CPUIDWords.toReply_ofReply (r : Silmaril.X86.Ext.Wire.CpuidReply) :
    (CPUIDWords.ofReply r).toReply = r := by
  cases r
  simp [CPUIDWords.toReply, CPUIDWords.ofReply]

/-- A CPUID implementation is a total raw oracle; interpretation and lawfulness are separate. -/
structure CPUIDQuery where
  leaf : UInt32
  subleaf : UInt32
  deriving DecidableEq, Repr

/-- A raw result retains arbitrary register words for every leaf and subleaf. -/
structure CPUIDResult (leaf : CPUIDLeaf) where
  words : CPUIDWords

/-- Interpreted leaf-0 data is available only for the leaf-0 query. -/
def CPUIDResult.leaf0 (r : CPUIDResult .zero) : Leaf0 := Leaf0.ofWords r.words

/-- A set of allowed raw CPUID observations. This keeps set reasoning separate
from the total oracle and from interpretation. -/
def CPUIDSet := CPUIDQuery → CPUIDWords → Prop

/-- Restrict a set to one exact leaf/subleaf query. -/
def CPUIDSet.at (leaf subleaf : UInt32) (P : CPUIDWords → Prop) : CPUIDSet :=
  fun q w => q = ⟨leaf, subleaf⟩ ∧ P w

/-- Restriction by an individual interpreted bit, not by whole-leaf availability. -/
def CPUIDSet.bit (leaf subleaf : UInt32) (get : CPUIDWords → UInt32) (bit : Nat)
    (wanted : Bool) : CPUIDSet :=
  CPUIDSet.at leaf subleaf (fun w => Leaf1.bit (get w) bit = wanted)

/-- Whole-leaf availability is a separate predicate from individual-bit gating. -/
def CPUIDSet.leafAvailable (maximum : UInt32) (leaf : UInt32) : Prop :=
  leaf.toNat ≤ maximum.toNat

/-- A partial specification implies another when every satisfying observation does. -/
def CPUIDSet.Implies (P Q : CPUIDSet) : Prop := ∀ q w, P q w → Q q w

instance : LE CPUIDSet := ⟨CPUIDSet.Implies⟩

theorem CPUIDSet.le_refl (P : CPUIDSet) : P ≤ P := fun _ _ h => h

theorem CPUIDSet.le_trans {P Q R : CPUIDSet} (hpq : P ≤ Q) (hqr : Q ≤ R) : P ≤ R :=
  fun q w h => hqr q w (hpq q w h)

/-- A total, raw CPUID implementation. Lawfulness is intentionally not baked into
observation: it is an additional predicate over the implementation. The subleaf is
retained even for leaves whose interpretation later ignores ECX. -/
structure CPUIDImplementation where
  result : CPUIDQuery → CPUIDWords

/-- A minimal range law for the first two leaves. It deliberately says nothing about
opaque, reserved, future, or subleaf-specific results. -/
def CPUIDLawful (c : CPUIDImplementation) : Prop :=
  1 ≤ (c.result ⟨0, 0⟩).eax.toNat

/-- The register effect used by the existing byte-faithful CPUID model. -/
def cpuidResult (c : CPUIDImplementation) (leaf subleaf : BitVec 32) :
    Silmaril.X86.Ext.Wire.CpuidReply :=
  (c.result ⟨UInt32.ofBitVec leaf, UInt32.ofBitVec subleaf⟩).toReply

/-- A concrete implementation can be supplied to the existing `Platform` oracle. -/
def CPUIDImplementation.platform (c : CPUIDImplementation) :
    Silmaril.X86.Ext.Wire.Platform :=
  ⟨fun leaf subleaf => c.result ⟨UInt32.ofBitVec leaf, UInt32.ofBitVec subleaf⟩ |>.toReply⟩

end Silmaril.X86.CPUID

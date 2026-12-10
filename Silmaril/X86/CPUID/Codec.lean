module

public import Silmaril.X86.CPUID.Registers

set_option warn.classDefReducibility false

/-!
# CPUID codecs over x86 register observations

The codec carriers below are exact observations of the named register sets.  They are small
records rather than whole machine states, while `RegisterFile.cpuidRegisters` and the write
laws in `Registers` connect them to the physical x86 file.  Each codec exposes both partial and
total sound/complete laws through the generic architecture-fragment classes.
-/

@[expose] public section

namespace Silmaril.X86.CPUID

open Silmaril.Machine.ArchFragment

/-- Conversion between the word-level CPUID output and the four output registers. -/
def CPUIDWords.toRegisters (w : CPUIDWords) : CPUIDRegisters :=
  ⟨w.eax.toBitVec, w.ebx.toBitVec, w.ecx.toBitVec, w.edx.toBitVec⟩

def CPUIDRegisters.toWords (r : CPUIDRegisters) : CPUIDWords :=
  ⟨UInt32.ofBitVec r.eax, UInt32.ofBitVec r.ebx, UInt32.ofBitVec r.ecx,
    UInt32.ofBitVec r.edx⟩

@[simp] theorem CPUIDRegisters.toWords_toRegisters (w : CPUIDWords) :
    w.toRegisters.toWords = w := by
  cases w
  simp [CPUIDWords.toRegisters, CPUIDRegisters.toWords]

@[simp] theorem CPUIDWords.toRegisters_toWords (r : CPUIDRegisters) :
    r.toWords.toRegisters = r := by
  cases r
  simp [CPUIDWords.toRegisters, CPUIDRegisters.toWords]

instance : SimplyRepresented CPUIDWords CPUIDRegisters where
  related w r := r = w.toRegisters

instance : TotalRepr CPUIDWords CPUIDRegisters where
  repr := CPUIDWords.toRegisters
  sound w r h := by
    exact h.symm
  complete w r h := by
    exact h.symm

instance : TotalParse CPUIDWords CPUIDRegisters where
  parse := CPUIDRegisters.toWords
  sound r w h := by
    change r = w.toRegisters
    rw [← h]
    exact (CPUIDWords.toRegisters_toWords r).symm
  complete r w h := by
    rw [h]
    exact CPUIDRegisters.toWords_toRegisters w

/-- The vendor registers are the non-EAX portion of leaf zero. -/
def VendorTriple.toRegisters (v : VendorTriple) : CPUID0Registers :=
  ⟨v.ebx.toBitVec, v.edx.toBitVec, v.ecx.toBitVec⟩

def CPUID0Registers.toVendor (r : CPUID0Registers) : VendorTriple :=
  ⟨UInt32.ofBitVec r.ebx, UInt32.ofBitVec r.edx, UInt32.ofBitVec r.ecx⟩

@[simp] theorem CPUID0Registers.toVendor_toRegisters (v : VendorTriple) :
    v.toRegisters.toVendor = v := by
  cases v
  simp [VendorTriple.toRegisters, CPUID0Registers.toVendor]

@[simp] theorem VendorTriple.toRegisters_toVendor (r : CPUID0Registers) :
    r.toVendor.toRegisters = r := by
  cases r
  simp [VendorTriple.toRegisters, CPUID0Registers.toVendor]

instance : SimplyRepresented VendorTriple CPUID0Registers where
  related v r := r = v.toRegisters

instance : TotalRepr VendorTriple CPUID0Registers where
  repr := VendorTriple.toRegisters
  sound v r h := by
    exact h.symm
  complete v r h := by
    exact h.symm

instance : TotalParse VendorTriple CPUID0Registers where
  parse := CPUID0Registers.toVendor
  sound r v h := by
    change r = v.toRegisters
    rw [← h]
    exact (VendorTriple.toRegisters_toVendor r).symm
  complete r v h := by
    rw [h]
    exact CPUID0Registers.toVendor_toRegisters v

/-- The complete leaf-zero output, including the maximum basic leaf in EAX. -/
def Leaf0.toRegisters (x : Leaf0) : CPUIDRegisters :=
  ⟨x.maximum.toBitVec, x.vendor.ebx.toBitVec, x.vendor.ecx.toBitVec, x.vendor.edx.toBitVec⟩

def CPUIDRegisters.toLeaf0 (r : CPUIDRegisters) : Leaf0 :=
  ⟨UInt32.ofBitVec r.eax, ⟨UInt32.ofBitVec r.ebx, UInt32.ofBitVec r.edx,
    UInt32.ofBitVec r.ecx⟩⟩

@[simp] theorem CPUIDRegisters.toLeaf0_toRegisters (x : Leaf0) :
    x.toRegisters.toLeaf0 = x := by
  cases x with
  | mk maximum vendor => cases vendor; simp [Leaf0.toRegisters, CPUIDRegisters.toLeaf0]

@[simp] theorem Leaf0.toRegisters_toLeaf0 (r : CPUIDRegisters) :
    r.toLeaf0.toRegisters = r := by
  cases r
  simp [Leaf0.toRegisters, CPUIDRegisters.toLeaf0]

instance : SimplyRepresented Leaf0 CPUIDRegisters where
  related x r := r = x.toRegisters

instance : TotalRepr Leaf0 CPUIDRegisters where
  repr := Leaf0.toRegisters
  sound x r h := by
    exact h.symm
  complete x r h := by
    exact h.symm

instance : TotalParse Leaf0 CPUIDRegisters where
  parse := CPUIDRegisters.toLeaf0
  sound r x h := by
    change r = x.toRegisters
    rw [← h]
    exact (Leaf0.toRegisters_toLeaf0 r).symm
  complete r x h := by
    rw [h]
    exact CPUIDRegisters.toLeaf0_toRegisters x

/-- Leaf-one raw data uses all four output registers. -/
def Leaf1.toRegisters (x : Leaf1) : CPUIDRegisters :=
  ⟨x.eax.toBitVec, x.ebx.toBitVec, x.ecx.toBitVec, x.edx.toBitVec⟩

def CPUIDRegisters.toLeaf1 (r : CPUIDRegisters) : Leaf1 :=
  ⟨UInt32.ofBitVec r.eax, UInt32.ofBitVec r.ebx, UInt32.ofBitVec r.ecx,
    UInt32.ofBitVec r.edx⟩

@[simp] theorem CPUIDRegisters.toLeaf1_toRegisters (x : Leaf1) :
    x.toRegisters.toLeaf1 = x := by
  cases x
  simp [Leaf1.toRegisters, CPUIDRegisters.toLeaf1]

@[simp] theorem Leaf1.toRegisters_toLeaf1 (r : CPUIDRegisters) :
    r.toLeaf1.toRegisters = r := by
  cases r
  simp [Leaf1.toRegisters, CPUIDRegisters.toLeaf1]

instance : SimplyRepresented Leaf1 CPUIDRegisters where
  related x r := r = x.toRegisters

instance : TotalRepr Leaf1 CPUIDRegisters where
  repr := Leaf1.toRegisters
  sound x r h := by
    exact h.symm
  complete x r h := by
    exact h.symm

instance : TotalParse Leaf1 CPUIDRegisters where
  parse := CPUIDRegisters.toLeaf1
  sound r x h := by
    change r = x.toRegisters
    rw [← h]
    exact (Leaf1.toRegisters_toLeaf1 r).symm
  complete r x h := by
    rw [h]
    exact CPUIDRegisters.toLeaf1_toRegisters x

/-- A leaf input is the EAX input register. -/
def CPUIDLeaf.toRegister (x : CPUIDLeaf) : BitVec 32 := x.value.toBitVec
def CPUIDLeaf.ofRegister (x : BitVec 32) : CPUIDLeaf := ⟨UInt32.ofBitVec x⟩

@[simp] theorem CPUIDLeaf.ofRegister_toRegister (x : CPUIDLeaf) :
    CPUIDLeaf.ofRegister x.toRegister = x := by
  cases x
  rfl

@[simp] theorem CPUIDLeaf.toRegister_ofRegister (x : BitVec 32) :
    (CPUIDLeaf.ofRegister x).toRegister = x := by simp [CPUIDLeaf.ofRegister, CPUIDLeaf.toRegister]

instance : SimplyRepresented CPUIDLeaf (BitVec 32) where
  related x r := r = x.toRegister

instance : TotalRepr CPUIDLeaf (BitVec 32) where
  repr := CPUIDLeaf.toRegister
  sound x r h := by
    exact h.symm
  complete x r h := by
    exact h.symm

instance : TotalParse CPUIDLeaf (BitVec 32) where
  parse := CPUIDLeaf.ofRegister
  sound r x h := by
    change r = x.toRegister
    rw [← h]
    exact (CPUIDLeaf.toRegister_ofRegister r).symm
  complete r x h := by
    rw [h]
    exact CPUIDLeaf.ofRegister_toRegister x

/-- A CPUID query samples EAX and ECX. -/
def CPUIDQuery.toRegisters (q : CPUIDQuery) : CPUIDInputRegisters :=
  ⟨q.leaf.toBitVec, q.subleaf.toBitVec⟩
def CPUIDInputRegisters.toQuery (r : CPUIDInputRegisters) : CPUIDQuery :=
  ⟨UInt32.ofBitVec r.eax, UInt32.ofBitVec r.ecx⟩

@[simp] theorem CPUIDInputRegisters.toQuery_toRegisters (q : CPUIDQuery) :
    q.toRegisters.toQuery = q := by
  cases q
  simp [CPUIDQuery.toRegisters, CPUIDInputRegisters.toQuery]

@[simp] theorem CPUIDQuery.toRegisters_toQuery (r : CPUIDInputRegisters) :
    r.toQuery.toRegisters = r := by
  cases r
  simp [CPUIDQuery.toRegisters, CPUIDInputRegisters.toQuery]

instance : SimplyRepresented CPUIDQuery CPUIDInputRegisters where
  related q r := r = q.toRegisters

instance : TotalRepr CPUIDQuery CPUIDInputRegisters where
  repr := CPUIDQuery.toRegisters
  sound q r h := by
    exact h.symm
  complete q r h := by
    exact h.symm

instance : TotalParse CPUIDQuery CPUIDInputRegisters where
  parse := CPUIDInputRegisters.toQuery
  sound r q h := by
    rw [← h]
    exact (CPUIDQuery.toRegisters_toQuery r).symm
  complete r q h := by
    rw [h]
    exact CPUIDInputRegisters.toQuery_toRegisters q

/-- Every dependent raw result uses the same four output registers. -/
def CPUIDResult.toRegisters {leaf : CPUIDLeaf} (r : CPUIDResult leaf) : CPUIDRegisters :=
  r.words.toRegisters

def CPUIDRegisters.toResult {leaf : CPUIDLeaf} (r : CPUIDRegisters) : CPUIDResult leaf :=
  ⟨r.toWords⟩

@[simp] theorem CPUIDRegisters.toResult_toRegisters {leaf : CPUIDLeaf} (r : CPUIDResult leaf) :
    r.toRegisters.toResult (leaf := leaf) = r := by
  cases r
  simp [CPUIDResult.toRegisters, CPUIDRegisters.toResult]

@[simp] theorem CPUIDResult.toRegisters_toResult {leaf : CPUIDLeaf} (r : CPUIDRegisters) :
    r.toResult (leaf := leaf).toRegisters = r := by
  simp [CPUIDResult.toRegisters, CPUIDRegisters.toResult]

instance (leaf : CPUIDLeaf) : SimplyRepresented (CPUIDResult leaf) CPUIDRegisters where
  related x r := r = x.toRegisters

instance (leaf : CPUIDLeaf) : TotalRepr (CPUIDResult leaf) CPUIDRegisters where
  repr := CPUIDResult.toRegisters
  sound x r h := by
    exact h.symm
  complete x r h := by
    exact h.symm

instance (leaf : CPUIDLeaf) : TotalParse (CPUIDResult leaf) CPUIDRegisters where
  parse := CPUIDRegisters.toResult (leaf := leaf)
  sound r x h := by
    change r = x.toRegisters
    rw [← h]
    exact (CPUIDResult.toRegisters_toResult (leaf := leaf) r).symm
  complete r x h := by
    rw [h]
    exact CPUIDRegisters.toResult_toRegisters x

end Silmaril.X86.CPUID

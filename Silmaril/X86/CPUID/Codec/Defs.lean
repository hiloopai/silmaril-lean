module

public import Silmaril.X86.CPUID.Defs
public import Silmaril.X86.Registers

/-! CPUID codecs. Tuple views and selected observations are equivalent
without imposing any interpretation or restrictions on the bits. -/

@[expose] public section
namespace Silmaril.X86.CPUID

open Silmaril.X86.Registers
open Silmaril.Machine.ArchFragment (Bijection TotalParse TotalRepr)

namespace Sets

def leaf := RegisterSet.names [.eax]
def input := RegisterSet.names [.eax, .ecx]
def vendor := RegisterSet.names [.ebx, .edx, .ecx]
def output := RegisterSet.names [.eax, .ebx, .ecx, .edx]

theorem leaf_core : leaf.subset RegisterSet.core := RegisterSet.names_subset (by decide)
theorem input_core : input.subset RegisterSet.core := RegisterSet.names_subset (by decide)
theorem vendor_core : vendor.subset RegisterSet.core := RegisterSet.names_subset (by decide)
theorem output_core : output.subset RegisterSet.core := RegisterSet.names_subset (by decide)
theorem leaf_input : leaf.subset input := RegisterSet.names_subset (by decide)
theorem vendor_output : vendor.subset output := RegisterSet.names_subset (by decide)

end Sets

abbrev CPUIDRegisters := Ext.Wire.CpuidReply

structure CPUID0Registers where
  ebx : BitVec 32
  edx : BitVec 32
  ecx : BitVec 32
  deriving DecidableEq, Repr

structure CPUIDInputRegisters where
  eax : BitVec 32
  ecx : BitVec 32
  deriving DecidableEq, Repr

open Machine.ArchFragment.Registers (tupleEquiv)

def eaxSelection : BitVec 32 ≃ Registers Sets.leaf :=
  (show BitVec 32 ≃ BitVec 32 × Unit from
    ⟨fun x => (x, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩).trans
    (tupleEquiv Register.Value [.eax] (by decide))

def inputSelection : CPUIDInputRegisters ≃ Registers Sets.input :=
  (show CPUIDInputRegisters ≃ BitVec 32 × BitVec 32 × Unit from
    ⟨fun x => (x.eax, x.ecx, ()), fun t => ⟨t.1, t.2.1⟩, fun _ => rfl, fun _ => rfl⟩).trans
    (tupleEquiv Register.Value [.eax, .ecx] (by decide))

def vendorSelection : CPUID0Registers ≃ Registers Sets.vendor :=
  (show CPUID0Registers ≃ BitVec 32 × BitVec 32 × BitVec 32 × Unit from
    ⟨fun x => (x.ebx, x.edx, x.ecx, ()), fun t => ⟨t.1, t.2.1, t.2.2.1⟩,
     fun _ => rfl, fun _ => rfl⟩).trans
    (tupleEquiv Register.Value [.ebx, .edx, .ecx] (by decide))

def outputSelection : CPUIDRegisters ≃ Registers Sets.output :=
  (show CPUIDRegisters ≃ BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × Unit from
    ⟨fun x => (x.eax, x.ebx, x.ecx, x.edx, ()), fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩,
     fun _ => rfl, fun _ => rfl⟩).trans
    (tupleEquiv Register.Value [.eax, .ebx, .ecx, .edx] (by decide))

instance : Bijection CPUIDLeaf (BitVec 32) :=
  ⟨⟨fun x => x.value.toBitVec, fun r => ⟨UInt32.ofBitVec r⟩, fun _ => rfl, fun _ => rfl⟩⟩

instance : Bijection CPUIDQuery CPUIDInputRegisters :=
  ⟨⟨fun q => ⟨q.leaf.toBitVec, q.subleaf.toBitVec⟩,
    fun r => ⟨UInt32.ofBitVec r.eax, UInt32.ofBitVec r.ecx⟩, fun _ => rfl, fun _ => rfl⟩⟩

instance : Bijection VendorTriple CPUID0Registers :=
  ⟨⟨fun v => ⟨v.ebx.toBitVec, v.edx.toBitVec, v.ecx.toBitVec⟩,
    fun r => ⟨UInt32.ofBitVec r.ebx, UInt32.ofBitVec r.edx, UInt32.ofBitVec r.ecx⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

instance : Bijection CPUIDWords CPUIDRegisters :=
  ⟨⟨CPUIDWords.toReply, CPUIDWords.ofReply, CPUIDWords.ofReply_toReply, CPUIDWords.toReply_ofReply⟩⟩

instance : Bijection CPUIDLeaf (Registers Sets.leaf) := Bijection.on eaxSelection
instance : Bijection CPUIDQuery (Registers Sets.input) := Bijection.on inputSelection
instance : Bijection VendorTriple (Registers Sets.vendor) := Bijection.on vendorSelection
instance : Bijection CPUIDWords (Registers Sets.output) := Bijection.on outputSelection

/-- For use by any lossless interpretation of the four raw words. -/
abbrev outputCodec {α : Type} (e : α ≃ CPUIDWords) : Bijection α (Registers Sets.output) :=
  Bijection.via e

instance : Bijection Leaf0 (Registers Sets.output) :=
  outputCodec ⟨Leaf0.toWords, Leaf0.ofWords, Leaf0.of_to, Leaf0.to_of⟩

instance : Bijection Leaf1 (Registers Sets.output) :=
  outputCodec ⟨Leaf1.toWords, Leaf1.ofWords, Leaf1.of_to, Leaf1.to_of⟩

instance (l : CPUIDLeaf) : Bijection (CPUIDResult l) (Registers Sets.output) :=
  outputCodec ⟨CPUIDResult.words, CPUIDResult.mk, fun _ => rfl, fun _ => rfl⟩

def inputQuery {F : Type} [Implements F RegisterSet.core] (f : F) : CPUIDQuery :=
  TotalParse.parse (selected Sets.input_core f)

def outputWords {F : Type} [Implements F RegisterSet.core] (f : F) : CPUIDWords :=
  TotalParse.parse (selected Sets.output_core f)

end Silmaril.X86.CPUID

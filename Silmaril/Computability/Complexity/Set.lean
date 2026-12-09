module

public import Silmaril.Computability.Complexity.Thms
public import Silmaril.Computability.Pds.Represent.Thms
public import Silmaril.Encoding.Carriers
public import Silmaril.Logic.Arithmetic.Hierarchy.Defs

/-! # Complexity classes as sets of languages

The canonical Nat classes use binary `Nat.bits` inputs. Bit-list and byte-list
classes below are transported through lossless encodings into those Nat
languages. The transport is extensional and preserves membership, while a
native machine-cost equivalence requires a separate simulation theorem.
-/

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

open Silmaril.Computability
open Silmaril.Computability.Complexity
open Silmaril.Computability.Pds.Represent
open Silmaril.Logic.Arithmetic

abbrev NatSet := Set Nat
abbrev Class := Set NatSet
abbrev Bits := List Bool
abbrev Bytes := List UInt8
abbrev BitSet := Set Bits
abbrev ByteSet := Set Bytes

def language (L : Language) : NatSet := {n | L n}

@[simp] theorem mem_language (L : Language) (n : Nat) : n ∈ language L ↔ L n := Iff.rfl

def P : Class := {L | Complexity.P .binary (fun n => n ∈ L)}
def NP : Class := {L | Complexity.NP .binary (fun n => n ∈ L)}
def coNP : Class := {L | Complexity.coNP .binary (fun n => n ∈ L)}
def PSPACE : Class := {L | Complexity.PSPACE .binary (fun n => n ∈ L)}
def EXPTIME : Class := {L | Complexity.EXPTIME .binary (fun n => n ∈ L)}

@[simp] theorem mem_P {L : NatSet} : L ∈ P ↔ Complexity.P .binary (fun n => n ∈ L) := Iff.rfl
@[simp] theorem mem_NP {L : NatSet} : L ∈ NP ↔ Complexity.NP .binary (fun n => n ∈ L) := Iff.rfl
@[simp] theorem mem_coNP {L : NatSet} : L ∈ coNP ↔ Complexity.coNP .binary (fun n => n ∈ L) := Iff.rfl
@[simp] theorem mem_PSPACE {L : NatSet} : L ∈ PSPACE ↔ Complexity.PSPACE .binary (fun n => n ∈ L) := Iff.rfl
@[simp] theorem mem_EXPTIME {L : NatSet} : L ∈ EXPTIME ↔ Complexity.EXPTIME .binary (fun n => n ∈ L) := Iff.rfl

def coNP' : Class := {L | Lᶜ ∈ NP}

theorem coNP_eq_complement_dual : coNP = coNP' := by
  ext L
  simp [coNP, coNP', Complexity.coNP]

def bitsNatLanguage (L : BitSet) : NatSet :=
  {n | ∃ bs, encodeBits bs = n ∧ bs ∈ L}

def bytesNatLanguage (L : ByteSet) : NatSet :=
  {n | ∃ bs, Carrier.natCode bs = n ∧ bs ∈ L}

def PBits : Set BitSet := {L | bitsNatLanguage L ∈ P}
def NPBits : Set BitSet := {L | bitsNatLanguage L ∈ NP}
def coNPBits : Set BitSet := {L | bitsNatLanguage L ∈ coNP}
def PSPACEBits : Set BitSet := {L | bitsNatLanguage L ∈ PSPACE}
def EXPTIMEBits : Set BitSet := {L | bitsNatLanguage L ∈ EXPTIME}

def PBytes : Set ByteSet := {L | bytesNatLanguage L ∈ P}
def NPBytes : Set ByteSet := {L | bytesNatLanguage L ∈ NP}
def coNPBytes : Set ByteSet := {L | bytesNatLanguage L ∈ coNP}
def PSPACEBytes : Set ByteSet := {L | bytesNatLanguage L ∈ PSPACE}
def EXPTIMEBytes : Set ByteSet := {L | bytesNatLanguage L ∈ EXPTIME}

@[simp] theorem mem_bitsNatLanguage_encodeBits (L : BitSet) (bs : Bits) :
    encodeBits bs ∈ bitsNatLanguage L ↔ bs ∈ L := by
  change natLanguage (fun xs => xs ∈ L) (encodeBits bs) ↔ bs ∈ L
  exact natLanguage_encodeBits (fun xs => xs ∈ L) bs

theorem mem_bytesNatLanguage_natCode (L : ByteSet) (bs : Bytes) :
    Carrier.natCode bs ∈ bytesNatLanguage L ↔ bs ∈ L := by
  constructor
  · rintro ⟨other, equal, member⟩
    exact Carrier.natCode_injective equal ▸ member
  · exact fun member => ⟨bs, rfl, member⟩

def firstOrderArithmeticSet (φ : Formula 1) : NatSet :=
  {n | φ.eval (fun _ => n)}

def firstOrderArithmetic : Class := Set.range firstOrderArithmeticSet

theorem mem_firstOrderArithmetic_iff {L : NatSet} :
    L ∈ firstOrderArithmetic ↔ ∃ φ : Formula 1, L = firstOrderArithmeticSet φ := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, rfl⟩

def SigmaArithmetic (level : Nat) : Class :=
  {L | ∃ φ : Silmaril.Logic.Arithmetic.Hierarchy.Sigma level 1,
    L = firstOrderArithmeticSet φ.toFormula}

def PiArithmetic (level : Nat) : Class :=
  {L | ∃ φ : Silmaril.Logic.Arithmetic.Hierarchy.Pi level 1,
    L = firstOrderArithmeticSet φ.toFormula}

end Silmaril.Computability.Complexity.ClassSet

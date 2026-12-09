module

public import Silmaril.Computability.Complexity.SetThms

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

open Silmaril.Computability.Pds.Represent
open Silmaril.Logic.Arithmetic

example : P ⊆ EXPTIME := P_subset_EXPTIME

example {L : NatSet} (member : L ∈ PSPACE) : Lᶜ ∈ PSPACE :=
  PSPACE_complement member

example (L : BitSet) (bs : Bits) :
    encodeBits bs ∈ bitsNatLanguage L ↔ bs ∈ L :=
  mem_bitsNatLanguage_encodeBits L bs

example (L : ByteSet) (bs : Bytes) :
    Carrier.natCode bs ∈ bytesNatLanguage L ↔ bs ∈ L :=
  mem_bytesNatLanguage_natCode L bs

example (φ : Formula 1) : firstOrderArithmeticSet φ ∈ firstOrderArithmetic :=
  ⟨φ, rfl⟩

example {A B : NatSet} (hA : A ∈ COMPUTABLE) (hB : B ∈ COMPUTABLE) :
    A ∪ B ∈ COMPUTABLE ∧ A ∩ B ∈ COMPUTABLE ∧ A \ B ∈ COMPUTABLE := by
  exact ⟨computableSet_union hA hB, computableSet_inter hA hB,
    computableSet_diff hA hB⟩

example : SingletonSets ⊆ FiniteSets := singletonSets_subset_finiteSets

example : FiniteSets ⊆ COMPUTABLE := finiteSets_subset_COMPUTABLE

example : FiniteSets ⊆ firstOrderArithmetic := finiteSets_subset_firstOrderArithmetic

end Silmaril.Computability.Complexity.ClassSet

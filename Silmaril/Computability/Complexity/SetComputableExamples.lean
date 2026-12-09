module

public import Silmaril.Computability.Complexity.SetComputable

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

open Silmaril.Computability.Pds.Represent

example {A B : NatSet} (hA : A ∈ COMPUTABLE) (hB : B ∈ COMPUTABLE) :
    A ∪ B ∈ COMPUTABLE ∧ A ∩ B ∈ COMPUTABLE ∧ A \ B ∈ COMPUTABLE := by
  exact ⟨computableSet_union hA hB, computableSet_inter hA hB,
    computableSet_diff hA hB⟩

example {A : NatSet} (hA : A ∈ COMPUTABLE) (c : Nat) :
    (fun n => n + c) ⁻¹' A ∈ COMPUTABLE :=
  computableSet_shift_preimage A c hA

example {A B : NatSet} (hA : A ∈ COMPUTABLE) (hB : B ∈ COMPUTABLE) :
    minkowskiSum A B ∈ COMPUTABLE :=
  computableSet_minkowskiSum hA hB

example {A B : NatSet} (hA : A ∈ COMPUTABLE) (hB : B ∈ COMPUTABLE) :
    productSet A B ∈ COMPUTABLE :=
  computableSet_productSet hA hB

example : SingletonSets ⊆ FiniteSets := singletonSets_subset_finiteSets

example : FiniteSets ⊆ COMPUTABLE := finiteSets_subset_COMPUTABLE

example : SingletonSets ⊆ COMPUTABLE := singletonSets_subset_COMPUTABLE

example : SingletonSets ⊆ firstOrderArithmetic :=
  singletonSets_subset_firstOrderArithmetic

example {L : BitSet} (hdecode : Computable decodeBits) (hL : ComputableBits L) :
    bitsNatLanguage L ∈ COMPUTABLE :=
  computableSet_bitsNatLanguage_of_computableCodec hdecode L hL

example {L : ByteSet} (hdecode : Computable Carrier.natDecode) (hL : ComputableBytes L) :
    bytesNatLanguage L ∈ COMPUTABLE :=
  computableSet_bytesNatLanguage_of_computableCodec hdecode L hL

end Silmaril.Computability.Complexity.ClassSet

module

public import Silmaril.Computability.Complexity.RationalEffective.Defs
public import Silmaril.Computability.Complexity.Rational.Thms
public import Silmaril.Computability.Complexity.Family.Thms
import Silmaril.Proofs.Computability.Complexity.RationalEffective

/-! # Effective rational presentations: closure, cuts and encoding change

The closure hypotheses of the generic transport lemmas are discharged here for
`computablePredClass`, using primitive recursive translations. -/

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

open Silmaril.Proofs.Computability.Complexity

@[simp] theorem mem_computablePredClass {L : NatSet} :
    L ∈ computablePredClass ↔ ComputablePred (· ∈ L) := by
  exact computableSet_iff_pred

theorem computablePredClass_eq_COMPUTABLE : computablePredClass = COMPUTABLE := rfl

theorem mem_NatCOMPUTABLE_iff {L : NatSet} :
    L ∈ NatCOMPUTABLE ↔ ComputablePred (· ∈ L) :=
  mem_computablePredClass

theorem mem_RatCOMPUTABLE_iff {S : RatSet} :
    S ∈ RatCOMPUTABLE ↔ decodeRat ⁻¹' S ∈ COMPUTABLE := Iff.rfl

theorem mem_RatCOMPUTABLE_pred_iff {S : RatSet} :
    S ∈ RatCOMPUTABLE ↔ ComputablePred (fun n => n ∈ decodeRat ⁻¹' S) := by
  rw [mem_RatCOMPUTABLE_iff]
  exact computableSet_iff_pred

@[simp] theorem realIn_COMPUTABLE_iff {x : ℝ} :
    RealIn decodeRat COMPUTABLE x ↔ natCut decodeRat x ∈ COMPUTABLE := Iff.rfl

/-- Preimage along a computable function preserves computable languages. -/
theorem preimageClosed_computablePredClass {f : Nat → Nat} (hf : Computable f) :
    PreimageClosed computablePredClass f :=
  RationalEffective.preimageClosed hf

theorem sectionClosed_computablePredClass : Family.SectionClosed computablePredClass :=
  fun L h k => preimageClosed_computablePredClass
    (Primrec₂.natPair.comp (Primrec.const k) Primrec.id).to_comp L h

theorem uniform_computablePredClass_iff {F : Family} :
    Family.Uniform computablePredClass F ↔ Family.UniformComputable F :=
  by
    change ComputableSet (Family.graph F) ↔ Family.UniformComputable F
    rw [computableSet_iff_pred]
    exact Family.uniformComputable_iff_graph.symm

theorem multiples_uniform : Family.Uniform computablePredClass multiples :=
  uniform_computablePredClass_iff.2 multiples_uniformComputable

/-! ## Natural numbers inside `decodeRat` -/

theorem natRange_primrecPred : PrimrecPred (· ∈ natRange) := RationalEffective.natRange_primrec

theorem natRetract_primrec : Primrec natRetract := RationalEffective.natRetract_primrec

theorem natCode_primrec : Primrec natCode := RationalEffective.natCode_primrec

theorem retractClosed_computablePredClass :
    RetractClosed computablePredClass natRange natRetract :=
  RationalEffective.retractClosed

/-- A Nat language is computable exactly when its image in `ℚ` is computable
in the `decodeRat` presentation. -/
theorem natToRat_mem_pull_computablePredClass_iff {L : NatSet} :
    natToRat L ∈ pull decodeRat computablePredClass ↔ L ∈ computablePredClass :=
  natToRat_mem_pull_iff natEmbedding retractClosed_computablePredClass
    (preimageClosed_computablePredClass natCode_primrec.to_comp)

/-! ## Rational lower cuts -/

/-- Comparing a code with a fixed rational, using only Nat arithmetic on the
numerator and denominator. -/
theorem computablePred_natCut_ratCast (r : ℚ) :
    ComputablePred (· ∈ natCut decodeRat r) :=
  RationalEffective.ratCut_computable r

theorem realIn_ratCast (r : ℚ) : RealIn decodeRat computablePredClass r :=
  computableSet_iff_pred.mpr (computablePred_natCut_ratCast r)

/-! ## Change of presentation -/

@[simp] theorem decodeRat_signedToRat (m : Nat) : decodeRat (signedToRat m) = decodeRatSigned m :=
  RationalEffective.decodeRat_signedToRat m

@[simp] theorem decodeRatSigned_ratToSigned (m : Nat) :
    decodeRatSigned (ratToSigned m) = decodeRat m :=
  RationalEffective.decodeRatSigned_ratToSigned m

theorem signedToRat_primrec : Primrec signedToRat := RationalEffective.signedToRat_primrec

theorem ratToSigned_primrec : Primrec ratToSigned := RationalEffective.ratToSigned_primrec

/-- The two presentations give the same computable rational sets. -/
theorem pull_decodeRatSigned_eq :
    pull decodeRatSigned computablePredClass = pull decodeRat computablePredClass :=
  pull_eq_of_translate decodeRat_signedToRat
    (preimageClosed_computablePredClass signedToRat_primrec.to_comp)
    decodeRatSigned_ratToSigned
    (preimageClosed_computablePredClass ratToSigned_primrec.to_comp)

theorem realIn_decodeRatSigned_iff {x : ℝ} :
    RealIn decodeRatSigned computablePredClass x ↔ RealIn decodeRat computablePredClass x := by
  simp only [realIn_iff_mem_pull, pull_decodeRatSigned_eq]

end Silmaril.Computability.Complexity.ClassSet

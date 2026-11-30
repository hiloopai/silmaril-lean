module

public import Silmaril.Logic.Halting.ZFC.Defs
import Silmaril.Proofs.Logic.Halting.ZFC.ProofSearch

public section

namespace Silmaril.Logic.Halting.ZFC

open SetTheory.Inductive

theorem halts_iff_checked (coding : ProofCoding) :
    (computation coding).Halts () ↔ ∃ code, coding.check code = true :=
  Proofs.Logic.Halting.ZFC.halts_iff_checked coding

/-- External correctness of the contradiction search. -/
theorem halts_iff_inconsistent (coding : ProofCoding) : (computation coding).Halts () ↔ Provable .bot :=
  Proofs.Logic.Halting.ZFC.halts_iff_inconsistent coding

/-- A genuine ZFC derivation of the internal equivalence between halting and inconsistency. -/
def Arithmetization.internalEquivalence (A : Arithmetization) :
    SetTheory.Inductive.ZFC.Derivation [] (.iff A.haltingSentence (A.provabilitySentence .bot)) :=
  Proofs.Logic.Halting.ZFC.internalEquivalence A

/-- Under the applicable Löb rule, proving the internal consistency claim yields a proof of
bottom. The required instance of Löb's rule is at the object-language sentence `⊥`. -/
theorem not_provable_consistency (A : Arithmetization) (loeb : A.Loeb)
    (consistent : Consistent) : ¬ Provable A.consistencySentence :=
  fun proof => consistent (loeb .bot proof)

/-- The negative halting sentence is conditionally unprovable by the same Löb argument. -/
theorem not_provable_nonhalting (A : Arithmetization) (loeb : A.Loeb)
    (consistent : Consistent) : ¬ Provable A.nonhaltingSentence := by
  rintro ⟨proof⟩
  exact not_provable_consistency A loeb consistent
    ⟨.impE (Proofs.Logic.Halting.ZFC.nonhaltingImpliesConsistency A) proof⟩

/-- The designated standard set model agrees with the finite operational search. -/
theorem standard_halting_iff (coding : ProofCoding) (A : Arithmetization)
    (standard : StandardInterpretation coding A) :
    A.haltingSentence.holds (M := ZFSet.{0}) ↔ (computation coding).Halts () :=
  Proofs.Logic.Halting.ZFC.standard_halting_iff coding A standard

/-- The interpretation of each polarity agrees with the intended computation in the set model. -/
theorem standard_represents (coding : ProofCoding) (A : Arithmetization)
    (standard : StandardInterpretation coding A) (φ : Halting.Sentence Unit) :
    (A.translate φ).holds (M := ZFSet.{0}) ↔ φ.Sat (computation coding) :=
  Proofs.Logic.Halting.ZFC.standard_represents coding A standard φ

/-- The internal proof predicate denotes theoremhood in the designated standard model. -/
theorem standard_provability_iff (coding : ProofCoding) (A : Arithmetization)
    (standard : StandardInterpretation coding A) (φ : Formula 0) :
    (A.provabilitySentence φ).holds (M := ZFSet.{0}) ↔ Provable φ :=
  Proofs.Logic.Halting.ZFC.standard_provability_iff coding A standard φ

/-- An actual ZFC proof of halting forces a real successful execution, by ZFC soundness at the
existing set model and the stated standard interpretation of the computation. -/
theorem halts_of_provable_halting (coding : ProofCoding) (A : Arithmetization)
    (standard : StandardInterpretation coding A) (proof : Provable A.haltingSentence) :
    (computation coding).Halts () := by
  obtain ⟨proof⟩ := proof
  exact (standard_halting_iff coding A standard).mp (SetTheory.Inductive.ZFC.zfSet_sound proof Fin.elim0 (by simp))

/-- The positive halting sentence is conditionally unprovable. Standard-model accuracy and
soundness for this sentence suffice in place of a global Σ₁ soundness assumption. -/
theorem not_provable_halting (coding : ProofCoding) (A : Arithmetization)
    (standard : StandardInterpretation coding A) (consistent : Consistent) :
    ¬ Provable A.haltingSentence :=
  fun proof => consistent ((halts_iff_inconsistent coding).mp (halts_of_provable_halting coding A standard proof))

/-- Produce an actual ZFC proof of the halting sentence from an accepted concrete code and its
numerical representation, by quantifying over the represented numeral. -/
def NumericalCertificates.proofOfAcceptedCode {coding : ProofCoding} {A : Arithmetization}
    (certificates : NumericalCertificates coding A) (code : Nat) (accepted : coding.check code = true) :
    SetTheory.Inductive.ZFC.Derivation [] A.haltingSentence :=
  Proofs.Logic.Halting.ZFC.proofOfAcceptedCode certificates code accepted

/-- Under numeral-wise proof production, a successful finite scan gives theoremhood. -/
theorem NumericalCertificates.provable_of_halts {coding : ProofCoding} {A : Arithmetization}
    (certificates : NumericalCertificates coding A) (halts : (computation coding).Halts ()) :
    Provable A.haltingSentence := by
  obtain ⟨code, accepted⟩ := (halts_iff_checked coding).mp halts
  exact ⟨certificates.proofOfAcceptedCode code accepted⟩

end Silmaril.Logic.Halting.ZFC

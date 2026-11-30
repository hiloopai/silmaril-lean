module

public import Silmaril.Logic.Arithmetic.Institution.Defs
public import Silmaril.Logic.Arithmetic.Hierarchy.Thms
public import Silmaril.Logic.Arithmetic.Soundness.Thms
import Silmaril.Proofs.Logic.Arithmetic.Institution.Basic

@[expose] public section

namespace Silmaril.Logic.Arithmetic.Institution

open CategoryTheory Silmaril.Inst
open Silmaril.Logic.Institution.Examples
open Metatheory Hierarchy
open ArithmeticToSecondOrder (formula height term)

/-- Agreement of the native translation with the existing UFOL Presburger model. -/
theorem presburgerFormula_eval {n : ℕ} (p : UFOL.Formula Buchi.presburgerSignature n)
    (e : Assignment n) : (presburgerFormula p).eval e ↔ p.Holds Buchi.presburgerModel e :=
  Proofs.Logic.Arithmetic.Institution.presburgerFormula_eval p e

/-- The additive first-order syntax embeds into native arithmetic with the same designated `ℕ`. -/
def presburgerToNat : Comorphism Buchi.presburger natInst :=
  Comorphism.ofPlain (P := Buchi.standardPlain Buchi.presburgerModel) (Q := natPlain)
    (𝟭 _) (fun _ => presburgerFormula) (fun _ _ => ())
    (fun _ _ φ => presburgerFormula_eval φ Fin.elim0) (fun _ _ => rfl) (fun _ _ => rfl)

theorem presburgerToNat_modelExpansive : presburgerToNat.ModelExpansive :=
  fun _ ⟨⟩ => ⟨natModel, rfl⟩

/-- Translation preserves and reflects truth at the designated standard models. -/
theorem compile_sat (φ : Sentence) :
    fullStandardRoom.Sat fullStandardModel (compileSentence φ) ↔ natRoom.Sat natModel φ :=
  Proofs.Logic.Arithmetic.Institution.compile_sat φ

/-- The actual PA compiler's sentence map is a comorphism of the designated-model institutions. -/
def natToFullStandard : Comorphism natInst fullStandardInst :=
  Comorphism.ofPlain (P := natPlain) (Q := fullStandardPlain)
    (𝟭 _) (fun _ => compileSentence) (fun _ _ => ())
    (fun _ _ => compile_sat) (fun _ _ => rfl) (fun _ _ => rfl)

theorem natToFullStandard_modelExpansive : natToFullStandard.ModelExpansive :=
  fun _ ⟨⟩ => ⟨fullStandardModel, rfl⟩

/-- A standard-sound native calculus maps actual derivations to satisfaction at `ℕ`. -/
def soundToNat {Ax : Soundness.AxiomFamily} (h : Soundness.StandardSound Ax) :
    inference Ax ⟶ modelInference natRoom natModel where
  map := id
  mapDerivation d := ⟨h _ ⟨d⟩⟩

/-- Full second-order derivations map to satisfaction in the designated full standard model. -/
def soundToFullStandard : ArithmeticToSecondOrder.closedInference .Z2Full ⟶
    modelInference fullStandardRoom fullStandardModel where
  map := id
  mapDerivation d := ⟨SecondOrderArithmetic.proof_fullStandard d _⟩

/-- Any PA derivation maps to a proof at the comorphism's translated conclusion. -/
def compileDerivation {φ : Sentence} (d : PAProof [] φ) :
    SecondOrderArithmetic.Proof .Z2Full ((natToFullStandard.sen signature φ).val) :=
  ArithmeticToSecondOrder.paToSOAInference.mapDerivation d

/-- Full SOA proofs of translated arithmetic sentences certify standard arithmetic truth. -/
theorem standardSound_of_soa {φ : Sentence}
    (d : SecondOrderArithmetic.Proof .Z2Full (compileSentence φ).val) :
    natRoom.Sat natModel φ :=
  (compile_sat φ).mp (soundToFullStandard.mapDerivation d).down

/-- A proof at any translated finite prenex level yields truth of that presentation at `ℕ`. -/
theorem prenexSound_of_soa {q : Quantifier} {level : ℕ} (p : Prenex q level 0)
    (d : SecondOrderArithmetic.Proof .Z2Full (compileSentence p.toFormula).val) :
    p.Realize Fin.elim0 :=
  (p.eval_toFormula Fin.elim0).mp (standardSound_of_soa d)

/-- The existential's named binder is the one chosen by the compiler for the unary body. -/
theorem compile_ex (p : Formula 1) : (compileSentence (.ex p)).val =
    .ex (height p) (formula 0 (Fin.cases (.var (height p)) Fin.elim0) p) := by
  change formula 0 Fin.elim0 (.ex p) = _
  simp only [formula, Nat.zero_add]

/-- Substituting the closed numeral at that binder computes the translated numeral instance. -/
theorem compile_subst_numeral (p : Formula 1) (n : ℕ) :
    (formula 0 (Fin.cases (.var (height p)) Fin.elim0) p).substNum (height p)
        (term Fin.elim0 (Term.numeral (n := 0) n)) =
      some (compileSentence (Soundness.numeralInstance p n)).val :=
  Proofs.Logic.Arithmetic.Institution.compile_subst_numeral p n

/-- The compiler represents negation by implication to its closed contradiction. -/
theorem compile_neg (φ : Sentence) : (compileSentence φ.neg).val =
    .imp (compileSentence φ).val ArithmeticToSecondOrder.falsum := rfl

/-- The existential and the numeral instances have the same witness condition at full standard SOA. -/
theorem compile_sat_ex (p : Formula 1) :
    fullStandardRoom.Sat fullStandardModel (compileSentence (.ex p)) ↔
      ∃ n, fullStandardRoom.Sat fullStandardModel (compileSentence (Soundness.numeralInstance p n)) :=
  (compile_sat _).trans ((Soundness.omegaLanguage.true_ex p).trans
    (exists_congr fun _ => (compile_sat _).symm))

/-- Proof preservation and reflection for the compiler image with PA provenance. -/
theorem compiled_provable_iff {φ : Sentence} :
    Nonempty (CompiledProof (compileSentence φ)) ↔ Soundness.Provable PAAxiom φ :=
  Proofs.Logic.Arithmetic.Institution.compiled_provable_iff

/-- ω-consistency transports in both directions for proofs with PA provenance. -/
theorem omegaConsistent_compiled_iff :
    Soundness.omegaLanguage.OmegaConsistent (fun φ => Nonempty (CompiledProof φ)) compileSentence ↔
      Soundness.OmegaConsistent PAAxiom := by
  simp only [OmegaLanguage.OmegaConsistent, Soundness.omegaLanguage, compiled_provable_iff]
  rfl

/-- Full SOA is ω-consistent on the translated unary arithmetic fragment, by its own soundness. -/
theorem omegaConsistent_fullStandard : Soundness.omegaLanguage.OmegaConsistent
    (ArithmeticToSecondOrder.closedInference .Z2Full).Provable compileSentence :=
  OmegaLanguage.omegaConsistent_of_arithSound (fun _ ⟨d⟩ => standardSound_of_soa d)

/-- For unrestricted target proofs of translated sentences, ω-consistency pulls back along
proof preservation. -/
theorem omegaConsistent_pa_of_soa (h : Soundness.omegaLanguage.OmegaConsistent
    (ArithmeticToSecondOrder.closedInference .Z2Full).Provable compileSentence) :
    Soundness.OmegaConsistent PAAxiom :=
  fun p ⟨d⟩ => let ⟨n, hn⟩ := h p ⟨compileDerivation d⟩
    ⟨n, fun ⟨dn⟩ => hn ⟨compileDerivation dn⟩⟩

end Silmaril.Logic.Arithmetic.Institution

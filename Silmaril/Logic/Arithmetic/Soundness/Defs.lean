module

public import Silmaril.Logic.Arithmetic.Completeness.QuantifierFree
public import Silmaril.Logic.Arithmetic.Hierarchy.Defs
public import Silmaril.Logic.Metatheory.ArithmeticSoundness

@[expose] public section

namespace Silmaril.Logic.Arithmetic.Soundness

open Hierarchy Metatheory

abbrev AxiomFamily := {n : ℕ} → Formula n → Type

/-- Inhabitation of an actual derivation with no undischarged hypotheses. -/
def Provable (Ax : AxiomFamily) (φ : Sentence) : Prop := Nonempty (Derivation Ax [] φ)

def TrueInNat (φ : Sentence) : Prop := φ.eval Fin.elim0

def numeralInstance (p : Formula 1) (k : ℕ) : Sentence := p.inst (Term.numeral k)

theorem true_numeralInstance (p : Formula 1) (k : ℕ) :
    TrueInNat (numeralInstance p k) ↔ p.eval (extend Fin.elim0 k) := by
  unfold TrueInNat numeralInstance
  rw [Formula.eval_inst, Completeness.eval_numeral]

def ValidStandard (Ax : AxiomFamily) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃φ : Formula n⦄, Ax φ → Valid φ

def StandardSound (Ax : AxiomFamily) : Prop := ∀ φ, Provable Ax φ → TrueInNat φ

/-- Soundness on syntactic Σ⁰_n presentations in the native formula language. -/
def SigmaSound (Ax : AxiomFamily) (level : ℕ) : Prop :=
  ∀ φ, IsSigma level φ → Provable Ax φ → TrueInNat φ

/-- Soundness on syntactic Π⁰_n presentations in the native formula language. -/
def PiSound (Ax : AxiomFamily) (level : ℕ) : Prop :=
  ∀ φ, IsPi level φ → Provable Ax φ → TrueInNat φ

abbrev Sigma1Sound (Ax : AxiomFamily) := SigmaSound Ax 1

/-- Ordinary consistency of the same calculus, stated as absence of a proof of ⊥. -/
def Consistent (Ax : AxiomFamily) : Prop := ¬ Provable Ax .bot

/-- The native arithmetic language instantiates the generic metatheory interface. -/
def omegaLanguage : OmegaLanguage where
  Sentence := Sentence
  IsSigma1 := IsSigma 1
  TrueInNat := TrueInNat
  Formula := Formula 1
  inst := numeralInstance
  neg := Formula.neg
  ex := Formula.ex
  true_neg _ := Iff.rfl
  true_ex p := exists_congr (fun k => (true_numeralInstance p k).symm)

/-- A formula with a provable existential has some numeral instance whose negation
is underivable. The formula may have any first-order quantifier complexity. -/
def OmegaConsistent (Ax : AxiomFamily) : Prop :=
  ∀ p : Formula 1, Provable Ax (.ex p) → ∃ k, ¬ Provable Ax (numeralInstance p k).neg

/-- Every false numeral instance of this unary formula has a refutation in the calculus. -/
def NumeralRefutable (Ax : AxiomFamily) (p : Formula 1) : Prop :=
  ∀ k, ¬ TrueInNat (numeralInstance p k) → Provable Ax (numeralInstance p k).neg

/-- A reduction of a syntactic Σ⁰₁ sentence to a single existential. The forward
implication is an actual derivation. The reverse implication is needed in ℕ.
Numeral refutations are for the body of this specific presentation. -/
def Sigma1Presentable (Ax : AxiomFamily) : Prop :=
  ∀ φ, IsSigma 1 φ →
    ∃ p : Formula 1, Provable Ax (.imp φ (.ex p)) ∧
      (TrueInNat (.ex p) → TrueInNat φ) ∧ NumeralRefutable Ax p

/-- The normalization portion of `Sigma1Presentable` using bounded unary bodies. -/
def BoundedSigma1Normalizes (Ax : AxiomFamily) : Prop :=
  ∀ φ, IsSigma 1 φ →
    ∃ p : BoundedFormula 1, Provable Ax (.imp φ (.ex p.toFormula)) ∧
      (TrueInNat (.ex p.toFormula) → TrueInNat φ)

/-- Inclusion of Q with proof preservation on axiom instances in every scope. -/
def ExtendsQ (Ax : AxiomFamily) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃φ : Formula n⦄, QAxiom φ → Nonempty (Derivation Ax [] φ)

end Silmaril.Logic.Arithmetic.Soundness

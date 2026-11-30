module

public import Silmaril.Logic.Halting.Defs
public import Silmaril.Logic.SetTheory.Inductive.ZFC
public import Silmaril.Logic.SetTheory.Nat

/-! # ZFC contradiction proof search

The theory is the repository's scoped pure-membership ZFC calculus. The search scans natural
numbers in increasing order, running the decoder for proofs of bottom. An executable decoder
is needed to instantiate the search as an executable program. The internal statements use
a separate arithmetization of the scan and proof checking in that same ZFC calculus. -/

@[expose] public section

namespace Silmaril.Logic.Halting.ZFC

open SetTheory.Inductive

/-- The object-language theoremhood predicate of independent ZFC. -/
def Provable (φ : Formula 0) : Prop := Nonempty (SetTheory.Inductive.ZFC.Derivation [] φ)

/-- Syntactic consistency for the specific ZFC calculus searched below. -/
def Consistent : Prop := ¬ Provable .bot

/-- A decoder for proof codes, with coverage of every actual closed ZFC derivation. Each
successful decoding already has the type of the verified derivation of its target sentence. -/
structure ProofCoding where
  decode : (φ : Formula 0) → Nat → Option (SetTheory.Inductive.ZFC.Derivation [] φ)
  complete : ∀ (φ : Formula 0) (d : SetTheory.Inductive.ZFC.Derivation [] φ), ∃ code, decode φ code = some d

/-- Check a candidate code for a derivation of bottom. -/
def ProofCoding.check (coding : ProofCoding) (code : Nat) : Bool :=
  (coding.decode .bot code).isSome

/-- Run the search on the first `fuel` candidate codes. A success persists as fuel increases. -/
def run (coding : ProofCoding) : Nat → Bool
  | 0 => false
  | fuel + 1 => run coding fuel || coding.check fuel

/-- The proof-search beaver starts once, with no input. A witness is fuel for a successful run. -/
def computation (coding : ProofCoding) : Computation Unit where
  Witness _ := Nat
  accepts _ fuel := run coding fuel = true

/-- Open formulas and local verification rules in the actual ZFC calculus. The free variable
is a candidate number. `scheduled` expresses that finite scan fuel suffices to reach it,
`checked` that the scanner's checker accepts it, and `proofCode φ` that it codes a proof of `φ`.

The rules express coverage of each valid code, soundness of a successful check, and completeness
of checking a valid code. They apply under every list of hypotheses in the one-variable context,
including the context introduced when eliminating an existential. -/
structure Arithmetization where
  scheduled : Formula 1
  checked : Formula 1
  proofCode : Formula 0 → Formula 1
  scheduleComplete : ∀ {Γ}, SetTheory.Inductive.ZFC.Derivation Γ (proofCode .bot) →
    SetTheory.Inductive.ZFC.Derivation Γ scheduled
  checkSound : ∀ {Γ}, SetTheory.Inductive.ZFC.Derivation Γ checked →
    SetTheory.Inductive.ZFC.Derivation Γ (proofCode .bot)
  checkComplete : ∀ {Γ}, SetTheory.Inductive.ZFC.Derivation Γ (proofCode .bot) →
    SetTheory.Inductive.ZFC.Derivation Γ checked

/-- The finite search has a scheduled candidate which passes its checker. -/
def Arithmetization.haltingSentence (A : Arithmetization) : Formula 0 :=
  .ex (.conj A.scheduled A.checked)

/-- The search has no such candidate. Object-language negation here is implication to bottom. -/
def Arithmetization.nonhaltingSentence (A : Arithmetization) : Formula 0 :=
  .imp A.haltingSentence .bot

/-- Interpret the core halting language for the single start of the contradiction search. -/
def Arithmetization.translate (A : Arithmetization) : Halting.Sentence Unit → Formula 0
  | .halts _ => A.haltingSentence
  | .nonhalts _ => A.nonhaltingSentence

/-- The proof predicate of this arithmetization, internal to ZFC. -/
def Arithmetization.provabilitySentence (A : Arithmetization) (φ : Formula 0) : Formula 0 :=
  .ex (A.proofCode φ)

/-- The internal consistency sentence for this proof predicate. -/
def Arithmetization.consistencySentence (A : Arithmetization) : Formula 0 :=
  .imp (A.provabilitySentence .bot) .bot

/-- Applicability hypothesis for Löb's theorem on the same arithmetized proof predicate.
A diagonal lemma and the Hilbert–Bernays–Löb derivability conditions can discharge this rule. -/
def Arithmetization.Loeb (A : Arithmetization) : Prop :=
  ∀ φ, Provable (.imp (A.provabilitySentence φ) φ) → Provable φ

/-- Standard-model accuracy of the three open formulas, using the existing von Neumann numerals.
The checker and proof predicate both exclude nonnumeric codes. Every numeral is scheduled. -/
structure StandardInterpretation (coding : ProofCoding) (A : Arithmetization) : Prop where
  scheduled : ∀ n, A.scheduled.eval (Fin.cons (SetTheory.numeral.{0} n) Fin.elim0)
  checked : ∀ x : ZFSet.{0}, A.checked.eval (Fin.cons x Fin.elim0) ↔
    ∃ n, x = SetTheory.numeral n ∧ coding.check n = true
  proofCode : ∀ (φ : Formula 0) (x : ZFSet.{0}), (A.proofCode φ).eval (Fin.cons x Fin.elim0) ↔
    ∃ n, x = SetTheory.numeral n ∧ (coding.decode φ n).isSome = true

/-- Proof-producing representability at concrete numeral instances, for the scoped membership
language where a numeral is specified by a unary formula. Each accepted code requires proofs
of scheduling and checker acceptance at that numeral, and a proof that the numeral exists. -/
structure NumericalCertificates (coding : ProofCoding) (A : Arithmetization) where
  numeral : Nat → Formula 1
  denotes : ∀ (n : Nat) (x : ZFSet.{0}), (numeral n).eval (Fin.cons x Fin.elim0) ↔
    x = SetTheory.numeral n
  existsNumeral : ∀ n, SetTheory.Inductive.ZFC.Derivation [] (.ex (numeral n))
  schedule : ∀ n {Γ}, SetTheory.Inductive.ZFC.Derivation Γ (numeral n) →
    SetTheory.Inductive.ZFC.Derivation Γ A.scheduled
  accept : ∀ n {Γ}, coding.check n = true → SetTheory.Inductive.ZFC.Derivation Γ (numeral n) →
    SetTheory.Inductive.ZFC.Derivation Γ A.checked

end Silmaril.Logic.Halting.ZFC

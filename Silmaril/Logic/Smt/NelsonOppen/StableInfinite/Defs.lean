module

public import Silmaril.Logic.Institution.Examples.FirstOrder
public import Mathlib.ModelTheory.Semantics

@[expose] public section

/-!
# Classical stable infiniteness

The two model properties use finite conjunctions of quantifier-free FOL formulas.
Satisfiability uses a nonempty carrier, as in classical first-order logic.
An arbitrary set of FOL sentences supplies the theory.

For the Mathlib translation, each symbol keeps its original sort profile as a tag.
The translation covers all FOL formulas and reverses indices because Silmaril
binds the first variable and Mathlib binds the last.
-/

namespace Silmaril.Logic.Smt.NelsonOppen.StableInfinite

open Silmaril.Logic.Institution.Examples

variable {Sg : FOL.Signature}

/-- Erase the sorts of a signature while keeping the original profiles on its symbols. -/
abbrev language (Sg : FOL.Signature) : FirstOrder.Language where
  Functions n := Σ w : Fin n → Sg.S, Σ s : Sg.S, Sg.Op n w s
  Relations n := Σ w : Fin n → Sg.S, Sg.Rel n w

/-- Transport a FOL structure to one carrier using equivalences at each sort. -/
@[instance_reducible]
def toMathlib (M : FOL.Structure Sg) {A : Type}
    (e : ∀ s, M.carrier s ≃ A) : (language Sg).Structure A where
  funMap f xs := e f.2.1 (M.op f.2.2 (fun i => (e (f.1 i)).symm (xs i)))
  RelMap r xs := M.rel r.2 (fun i => (e (r.1 i)).symm (xs i))

/-- Read a Mathlib structure as a FOL structure with the same carrier at every sort. -/
def ofMathlib {A : Type} (P : (language Sg).Structure A) : FOL.Structure Sg where
  carrier _ := A
  op o xs := P.funMap ⟨_, _, o⟩ xs
  rel r xs := P.RelMap ⟨_, r⟩ xs

/-- Translate a FOL term into Mathlib syntax over the reversed context. -/
def translateTerm {k : ℕ} {Γ : Fin k → Sg.S} :
    {s : Sg.S} → EQ.Term Sg.toSignature Γ s → (language Sg).Term (Empty ⊕ Fin k)
  | _, .var i => .var (.inr i.rev)
  | _, .app o args => .func ⟨_, _, o⟩ (fun i => translateTerm (args i))

/-- Translate a FOL formula into Mathlib syntax over the reversed context. -/
def translate {k : ℕ} {Γ : Fin k → Sg.S} :
    FOL.Formula Sg Γ → (language Sg).BoundedFormula Empty k
  | .eq t u => .equal (translateTerm t) (translateTerm u)
  | .rel r args => .rel ⟨_, r⟩ (fun i => translateTerm (args i))
  | .tt => ⊤
  | .not φ => (translate φ).not
  | .and φ ψ => translate φ ⊓ translate ψ
  | .all _ φ => .all (translate φ)

/-- The fragment used in the classical stable-infinity property. -/
def QuantifierFree : {k : ℕ} → {Γ : Fin k → Sg.S} → FOL.Formula Sg Γ → Prop
  | _, _, .eq .. | _, _, .rel .. | _, _, .tt => True
  | _, _, .not φ => QuantifierFree φ
  | _, _, .and φ ψ => QuantifierFree φ ∧ QuantifierFree ψ
  | _, _, .all .. => False

/-- Simultaneous satisfaction of the theory and a finite conjunction under one valuation. -/
def Satisfies {k : ℕ} {Γ : Fin k → Sg.S} (T : Set (FOL.Sentence Sg))
    (Δ : List (FOL.Formula Sg Γ)) (M : FOL.Structure Sg)
    (ρ : ∀ i, M.carrier (Γ i)) : Prop :=
  (∀ σ ∈ T, σ.Holds M) ∧ ∀ φ ∈ Δ, φ.Holds M ρ

/-- Stable infiniteness at the unique sort `s`: any classically satisfiable quantifier-free
conjunction has a theory model with infinite carrier. -/
def StablyInfinite (s : Sg.S) (T : Set (FOL.Sentence Sg)) : Prop :=
  ∀ {k : ℕ} {Γ : Fin k → Sg.S} (Δ : List (FOL.Formula Sg Γ)),
    (∀ φ ∈ Δ, QuantifierFree φ) →
    (∃ (M : FOL.Structure Sg) (ρ : ∀ i, M.carrier (Γ i)),
      Nonempty (M.carrier s) ∧ Satisfies T Δ M ρ) →
    ∃ (M : FOL.Structure Sg) (ρ : ∀ i, M.carrier (Γ i)),
      Infinite (M.carrier s) ∧ Satisfies T Δ M ρ

/-- Common countably infinite carrier availability: each such conjunction has a model on
`ℕ`. The carrier type is fixed, and the symbol interpretations may depend on the conjunction. -/
def NatModelProperty (s : Sg.S) (T : Set (FOL.Sentence Sg)) : Prop :=
  ∀ {k : ℕ} {Γ : Fin k → Sg.S} (Δ : List (FOL.Formula Sg Γ)),
    (∀ φ ∈ Δ, QuantifierFree φ) →
    (∃ (M : FOL.Structure Sg) (ρ : ∀ i, M.carrier (Γ i)),
      Nonempty (M.carrier s) ∧ Satisfies T Δ M ρ) →
    ∃ (N : FOL.Structure Sg) (ρ : ∀ i, N.carrier (Γ i)),
      (∀ t, N.carrier t = ℕ) ∧ Satisfies T Δ N ρ

end Silmaril.Logic.Smt.NelsonOppen.StableInfinite

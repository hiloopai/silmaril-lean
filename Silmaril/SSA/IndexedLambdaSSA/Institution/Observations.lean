module

public import Silmaril.SSA.IndexedLambdaSSA.Expansion.Thms
public import Silmaril.SSA.IndexedProducts.Institution
public import Silmaril.SSA.Isotope.Institution.Thms

/-!
# Operational institutions and the single-exit comparison

The first quotient identifies identical expansions. The second identifies
programs with the same returns, faults and divergences at every native model.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Observations

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.Logic.Institution.Observational (Sentence)
open Silmaril.Isotope.Morphism
open Silmaril.Isotope.Institution.Observational
open IndexedProducts (Split)

universe u v w

variable (p : Profile) (Φ : Type u) (labels n : Nat)

abbrev Scoped := {r : Region p Φ // r.expand.Scoped labels n}

def scopedSplit : Split (Scoped p Φ labels n) (SSAIter.ScopedRegion Φ labels n) where
  expand r := ⟨r.val.expand, r.property⟩
  quote r := ⟨Region.quote p r.val, by rw [Region.expand_quote]; exact r.property⟩
  expand_quote r := Subtype.ext (Region.expand_quote p r.val)

def sentenceEquiv {X Y : Type u} (e : X ≃ Y) : Sentence X ≃ Sentence Y where
  toFun := Sentence.map e
  invFun := Sentence.map e.symm
  left_inv a := by cases a <;> simp [Sentence.map]
  right_inv a := by cases a <;> simp [Sentence.map]

/-- The observational quotient can be taken directly on raw programs. -/
def observed {X Y : Type u} (s : Split X Y) (b : Setoid Y) :
    Quotient (Setoid.comap s.expand b) ≃ Quotient b where
  toFun := Quotient.map s.expand (fun _ _ h => h)
  invFun := Quotient.map s.quote (fun x y h => by
    change b.r (s.expand (s.quote x)) (s.expand (s.quote y))
    simpa only [s.expand_quote] using h)
  left_inv q := Quotient.inductionOn q fun x =>
    Quotient.sound (show b.r (s.expand (s.quote (s.expand x))) (s.expand x) by rw [s.expand_quote])
  right_inv q := Quotient.inductionOn q fun x => congrArg (Quotient.mk b) (s.expand_quote x)

variable {Φ} (B : Behaviour.{u,v,w} Φ) {X : Nat → Type u} (e : ∀ n, X n ≃ B.Prog n)

/-- Preserve equality and refinement sentences, including the full range of native observations. -/
def behaviour : Behaviour.{u,v,w} Φ where
  Prog := X
  Out := B.Out
  beh M a := B.beh M (e _ a)

def binaryIso : Iso (C := CoIns) (behaviour B e).inst B.inst :=
  IndexedProducts.coInsIso (Discrete.natIso fun n =>
    IndexedProducts.roomIso (sentenceEquiv (e n.as)) (Iso.refl _) (fun _ a => by cases a <;> rfl))

variable (Φ)

def regions : Behaviour.{u,v,w} Φ := behaviour (lambdaSSA.{u,v,w} Φ labels)
  (fun n => (scopedSplit p Φ labels n).equiv)

def terms : Behaviour.{u,v,w} Φ := behaviour (letIter.{u,v,w} Φ)
  (fun n => (Iter.presentation (ν := Empty) (Φ := Φ) (n := n) p).equiv)

def regionsIso : Iso (C := CoIns) (regions.{u,v,w} p Φ labels).inst (lambdaSSA.{u,v,w} Φ labels).inst :=
  binaryIso _ _

def termsIso : Iso (C := CoIns) (terms.{u,v,w} p Φ).inst (letIter.{u,v,w} Φ).inst :=
  binaryIso _ _

def regionsQ : Behaviour.{u,v,w} Φ := behaviour (lambdaSSAQ.{u,v,w} Φ)
  (fun n => observed (scopedSplit p Φ 1 n) (SSAIter.regionSetoid.{u,v,w} Φ 1 n))

def termsQ : Behaviour.{u,v,w} Φ := behaviour (letIterQ.{u,v,w} Φ)
  (fun n => observed (Iter.presentation p) (SSAIter.termSetoid.{u,v,w} Φ n))

def regionsQIso : Iso (C := CoIns) (regionsQ.{u,v,w} p Φ).inst (lambdaSSAQ.{u,v,w} Φ).inst :=
  binaryIso _ _

def termsQIso : Iso (C := CoIns) (termsQ.{u,v,w} p Φ).inst (letIterQ.{u,v,w} Φ).inst :=
  binaryIso _ _

/-- Compile and encode using the existing observational compiler isomorphism. -/
def singleExitIso (q : Profile) :
    Iso (C := CoIns) (termsQ.{u,v,w} p Φ).inst (regionsQ.{u,v,w} q Φ).inst :=
  termsQIso p Φ ≪≫ iterSSAIso Φ ≪≫ (regionsQIso q Φ).symm

end Silmaril.SSA.IndexedLambdaSSA.Observations

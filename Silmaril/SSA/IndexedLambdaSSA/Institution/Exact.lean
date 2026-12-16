module

public import Silmaril.SSA.IndexedLambdaSSA.Institution.Presentation
public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Thms
public import Silmaril.SSA.Isotope.Institution.Relational.LetIter.Thms

/-!
# LetIter with arbitrary free contexts and proof-relevant sentences

An operation algebra may distinguish two derivations of the same term. The
quotient key therefore includes the full native derivation.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Institution.Exact

open Silmaril.Isotope CategoryTheory Silmaril.Logic.Institution
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.Institution.Relational.LetIter (Program Sentence)
open Silmaril.Isotope.Theory (TypingIndex)
open IndexedProducts (Split)

universe u v

variable {τ ε ν : Type u} [DecidableEq ν] [TypeFormers τ] (p : Profile)
  (Γ : Ctx ν τ) (P : InstrSig τ ε)

/-- A surface term and a specified derivation for its expansion. -/
structure Side (i : TypingIndex τ) where
  term : Iter p ν P.Instr i.depth
  typed : Iter.Typed Γ i.bound term i.result
  native : Program P Γ i
  agrees : term.expand = native.1

def split (i : TypingIndex τ) : Split (Side p Γ P i) (Program P Γ i) where
  expand := Side.native
  quote x := ⟨Iter.quote p x.1, Iter.typed_quote p x.2.toHasType, x, Iter.expand_quote p x.1⟩
  expand_quote _ := rfl

abbrev Equation := Σ i, (split p Γ P i).Classes × (split p Γ P i).Classes

def equations : Equation p Γ P ≃ Sentence P Γ :=
  Equiv.sigmaCongrRight fun i => Equiv.prodCongr (split p Γ P i).equiv (split p Γ P i).equiv

def algebra : InstrSig τ ε ⥤ Room :=
  present (Isotope.Institution.LetIter.inst Γ) (equations p Γ)

def algebraIso : algebra (ε := ε) p Γ ≅ Isotope.Institution.LetIter.inst Γ :=
  toBinary _ (equations p Γ)

variable (D : τ → Type v) [Semantics.ProductModel D] [Semantics.UnitModel D]
    [Semantics.CoproductModel D]

def relational : InstrSig τ ε ⥤ Room :=
  present (Isotope.Institution.Relational.LetIter.institution D Γ) (equations p Γ)

def relationalIso : relational (ε := ε) p Γ D ≅ Isotope.Institution.Relational.LetIter.institution D Γ :=
  toBinary (Isotope.Institution.Relational.LetIter.institution D Γ) (equations p Γ)

variable {p Γ P} {Q : InstrSig τ ε} {i : TypingIndex τ}

def Side.map (g : P ⟶ Q) (a : Side p Γ P i) : Side p Γ Q i where
  term := a.term.mapInstr g.instr
  typed := a.typed.mapInstr ⟨g.source, g.target⟩
  native := Program.translate g a.native
  agrees := by
    rw [Iter.expand_mapInstr, a.agrees]
    exact (Isotope.Institution.LetIter.translate_fst Γ g a.native).symm

def Side.equate (a b : Side p Γ P i) : Equation p Γ P :=
  ⟨i, (split p Γ P i).classOf a, (split p Γ P i).classOf b⟩

theorem algebra_map (g : P ⟶ Q) (a b : Side p Γ P i) :
    ((algebra p Γ).map g).sen (a.equate b) = (a.map g).equate (b.map g) :=
  (equations p Γ Q).injective (map_expand (Isotope.Institution.LetIter.inst Γ) (equations p Γ) g _)

theorem relational_map (g : P ⟶ Q) (a b : Side p Γ P i) :
    ((relational p Γ D).map g).sen (a.equate b) = (a.map g).equate (b.map g) :=
  (equations p Γ Q).injective
    (map_expand (Isotope.Institution.Relational.LetIter.institution D Γ) (equations p Γ) g _)

end Silmaril.SSA.IndexedLambdaSSA.Institution.Exact

module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Surface.Typing

/-! # Restrict selected endpoints to independently typed spellings -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers

open CategoryTheory Silmaril.Isotope
open Isotope.Institution (InstrSig)
open IndexedProducts (Split)
open Theory (TypingIndex)

universe u

variable {τ ν ε : Type u} [DecidableEq ν] [TypeFormers τ]
  (p : Profile) (Γ : Ctx ν τ) (P : InstrSig τ ε) (i : TypingIndex τ)

abbrev Seq.Checked := {a : Seq.Side p Γ P i // Iter.Typed Γ i.bound a.term.val i.result}

abbrev Case.Checked := {a : Case.Side p Γ P i // Iter.Typed Γ i.bound a.term.val i.result}

def Seq.Checked.split : Split (Checked p Γ P i) (Isotope.Institution.Relational.LetSeq.Program P Γ i) where
  expand a := a.val.native
  quote x := ⟨(Seq.split p Γ P i).quote x, typed_quote p x.2.toHasType⟩
  expand_quote _ := rfl

def Case.Checked.split : Split (Checked p Γ P i) (Isotope.Institution.Relational.LetCase.Program P Γ i) where
  expand a := a.val.native
  quote x := ⟨(Case.split p Γ P i).quote x, typed_quote p x.2.toHasType⟩
  expand_quote _ := rfl

/-- Forgetting the surface check loses no selected equations. -/
def Seq.Checked.forget : Equation (split p Γ P) ≃ Equation (Seq.split p Γ P) :=
  (Tiers.equations (split p Γ P)).trans (Seq.equations p Γ P).symm

def Case.Checked.forget : Equation (split p Γ P) ≃ Equation (Case.split p Γ P) :=
  (Tiers.equations (split p Γ P)).trans (Case.equations p Γ P).symm

variable {p Γ P i} {Q : InstrSig τ ε}

/-- Every surface-typed term has at least one exact binary witness. -/
theorem Seq.Checked.exists_selection (a : Term p ν P.Instr i.depth) (h : Iter.Typed Γ i.bound a.val i.result) :
    ∃ x : Checked p Γ P i, x.val.term = a := by
  obtain ⟨d⟩ := LetSeq.LocallyNameless.Derivation.ofHasType (typed_lower a h)
  exact ⟨⟨select a d, h⟩, rfl⟩

theorem Case.Checked.exists_selection (a : Term p ν P.Instr i.depth) (h : Iter.Typed Γ i.bound a.val i.result) :
    ∃ x : Checked p Γ P i, x.val.term = a := by
  obtain ⟨d⟩ := LetCase.LocallyNameless.Derivation.ofHasType (typed_lower a h)
  exact ⟨⟨select a d, h⟩, rfl⟩

def Seq.Checked.map (g : P ⟶ Q) (a : Checked p Γ P i) : Checked p Γ Q i :=
  ⟨Seq.map g a.val, a.property.mapInstr ⟨g.source, g.target⟩⟩

def Case.Checked.map (g : P ⟶ Q) (a : Checked p Γ P i) : Checked p Γ Q i :=
  ⟨Case.map g a.val, a.property.mapInstr ⟨g.source, g.target⟩⟩

def Seq.Checked.toCase (a : Checked p Γ P i) : Case.Checked p Γ P i := ⟨Seq.toCase a.val, a.property⟩

def Case.Checked.toIter (a : Checked p Γ P i) : Institution.Exact.Side p Γ P i :=
  Case.toIter a.val a.property

def Seq.Checked.equate (a b : Checked p Γ P i) := Tiers.equate (split p Γ P) a b

def Case.Checked.equate (a b : Checked p Γ P i) := Tiers.equate (split p Γ P) a b

theorem Seq.Checked.forget_equate (a b : Checked p Γ P i) :
    forget p Γ P (equate a b) = Seq.equate a.val b.val :=
  (Seq.equations p Γ P).symm_apply_eq.mpr rfl

theorem Case.Checked.forget_equate (a b : Checked p Γ P i) :
    forget p Γ P (equate a b) = Case.equate a.val b.val :=
  (Case.equations p Γ P).symm_apply_eq.mpr rfl

end Silmaril.SSA.IndexedLambdaSSA.Tiers

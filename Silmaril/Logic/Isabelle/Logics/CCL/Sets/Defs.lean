module

public import Silmaril.Logic.Isabelle.Logics.CCL.Programs.Thms

/-! # Sets of CCL programs and the two generators from CCL.thy -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

def behavior : Setoid Term := ⟨Equiv, Equiv.refl, Equiv.symm, Equiv.trans⟩
abbrev Program := Quotient behavior
def cls (t : Term) : Program := Quotient.mk behavior t

theorem cls_eq {s t : Term} : cls s = cls t ↔ Equiv s t := Quotient.eq

/-- Isabelle's relations are sets of object-language pairs. -/
def edge (R : Set Program) (s t : Term) := cls (.pair s t) ∈ R

def SIM (R : Set Program) (s t : Term) :=
  ∃ v w : Value, cls s = cls v.term ∧ cls t = cls w.term ∧ Matches (edge R) v w

/-- `false` gives POgen, `true` gives EQgen. Only EQgen tests the second bottom. -/
def gen (twoSided : Bool) (R : Set Program) : Set Program :=
  {q | ∃ s t, q = cls (.pair s t) ∧
    ((cls s = cls .bot ∧ (twoSided = true → cls t = cls .bot)) ∨ SIM R s t)}

/-- These sets exist even for nonmonotone functions. Unfolding requires monotonicity. -/
def lfp {α : Type*} (f : Set α → Set α) : Set α := sInf {X | f X ⊆ X}
def gfp {α : Type*} (f : Set α → Set α) : Set α := sSup {X | X ⊆ f X}

def PO := gfp (gen false)
def EQ := gfp (gen true)

end Silmaril.Logic.Isabelle.Logics.CCL

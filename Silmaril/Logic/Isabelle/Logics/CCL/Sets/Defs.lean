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

/-- Canonical witnesses for the existential pair and lambda cases in SIM. -/
def Term.repair (s : Term) := Term.pair s.fst s.snd
def Term.eta (s : Term) := Term.lam (.app .env .x) s

def Shape (R : Set Program) (s t : Term) : Prop :=
  (Equiv s .tt ∧ Equiv t .tt) ∨ (Equiv s .ff ∧ Equiv t .ff) ∨
  (Equiv s s.repair ∧ Equiv t t.repair ∧ edge R s.fst t.fst ∧ edge R s.snd t.snd) ∨
  (Equiv s s.eta ∧ Equiv t t.eta ∧ ∀ x, edge R (.app s x) (.app t x))

/-- These sets exist even for nonmonotone functions. Unfolding requires monotonicity. -/
def lfp {α : Type*} (f : Set α → Set α) : Set α := sInf {X | f X ⊆ X}
def gfp {α : Type*} (f : Set α → Set α) : Set α := sSup {X | X ⊆ f X}

/-- The closure used by the strong coinduction rule of Gfp.thy. -/
def closure {α : Type*} (f : Set α → Set α) (A : Set α) :=
  lfp (fun X => f X ∪ A ∪ gfp f)

def PO := gfp (gen false)
def EQ := gfp (gen true)

end Silmaril.Logic.Isabelle.Logics.CCL

module

public import Silmaril.Logic.Lem.ToHOL.Terms.Thms
public import Silmaril.Logic.Lem.Core.Institution.Thms

/-! # Lowering assertions and equations to hypothesis-free HOL sequents -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core
open Institution.Metatheory.HOL (Seq)

variable {F : Fragment} {n d : Nat} {l : Layout n} {Γ : Ctx n d}
  {b : Binding F l} {t : Term F Γ .bool} {u : HOLLight.Tm}

/-- Free names of the conclusion are universally quantified by sequent satisfaction. -/
def Represents.sequent (e : Represents b 0 t u) (h : Fits l.types Γ []) : Seq l.sign :=
  Seq.closed u (Represents.typed (Δ := []) e h)

/-- Compare two terms of any common result type under the same free names. -/
def Represents.equation {a : Ty n} {p q : Term F Γ a} {x y : HOLLight.Tm}
    (left : Represents b 0 p x) (right : Represents b 0 q y) (h : Fits l.types Γ []) :
    Seq l.sign :=
  Seq.closed (HOLLight.Tm.equal (ty l.types a) x y)
    (.equal (wellFormed (left.covers h.covers)) (Represents.typed (Δ := []) left h)
      (Represents.typed (Δ := []) right h))

/-- Link a premise to an assertion with the same type parameters. Its
term context may differ from the context of the conclusion. -/
def LinkedPremise (b : Binding F l) (ps : Set (Sentence F)) (s : Seq l.sign) : Prop :=
  ∃ (d : Nat) (Γ : Ctx n d) (t : Term F Γ .bool) (u : HOLLight.Tm)
    (e : Represents b 0 t u) (h : Fits l.types Γ []),
    t.close ∈ ps ∧ e.sequent h = s

universe w

/-- Every source model of the assumptions has a representation at each
assignment satisfying all of the proposed HOL assumptions together. -/
def Binding.Realizable (b : Binding F l) (ps : Set (Sentence F)) (Δ : Set (Seq l.sign)) : Prop :=
  ∀ (M : Interpretation F), (∀ p ∈ ps, p.holds M) → ∀ δ,
    ∃ N : HOLLight.Model.{w} l.sig, Nonempty (Representation b M.terms δ N) ∧
      CategoryTheory.Discrete.mk N ∈ (Institution.Metatheory.HOL.room l.sign).modelsOf Δ

end Silmaril.Logic.Lem.ToHOL

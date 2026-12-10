module

public import Silmaril.Logic.Lem.ToHOL.Terms.Thms
public import Silmaril.Logic.Lem.Core.Institution.Thms

/-! # Lowering Boolean assertions to hypothesis-free HOL sequents -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core
open Institution.Metatheory.HOL (Seq)

variable {F : Fragment} {n d : Nat} {l : Layout n} {Γ : Ctx n d}
  {b : Binding F l} {t : Term F Γ .bool} {u : HOLLight.Tm}

/-- Free names of the conclusion are universally quantified by sequent satisfaction. -/
def Represents.sequent (e : Represents b 0 t u) (h : Fits l.types Γ []) : Seq l.sign :=
  Seq.closed u (Represents.typed (Δ := []) e h)

/-- Link a premise to an assertion with the same type parameters. Its
term context may differ from the context of the conclusion. -/
def LinkedPremise (b : Binding F l) (ps : Set (Sentence F)) (s : Seq l.sign) : Prop :=
  ∃ (d : Nat) (Γ : Ctx n d) (t : Term F Γ .bool) (u : HOLLight.Tm)
    (e : Represents b 0 t u) (h : Fits l.types Γ []),
    t.close ∈ ps ∧ e.sequent h = s

end Silmaril.Logic.Lem.ToHOL

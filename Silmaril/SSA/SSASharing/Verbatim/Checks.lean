module

import Silmaril.SSA.SSASharing.Verbatim.Thms
import Silmaril.SSA.SSAOrdinary.Paper.Defs

/-! Test the exceptions with Ghalayini and Krishnaswami's Figure 23 atom test. -/

open SSA SSA.Sharing.Verbatim

variable {S : Sig} {Γ L : Ctx S} {A : S.Ty}

example : Ord.Paper.NormalForm true (bindUnit S) ∧
    round (bindUnit S) ≠ bindUnit S ∧ Rgn.Eqv (round (bindUnit S)) (bindUnit S) :=
  ⟨⟨rfl, rfl⟩, round_unit_ne S, Rgn.back_tr _⟩

example (x : Var Γ .zero) (r : Rgn S (A :: Γ) L) :
    Ord.Paper.atomic (Tm.abort (.var x) : Tm S .pure Γ A) ∧
    round (.let_ (ε := .pure) (.abort (.var x)) r) ≠ .let_ (ε := .pure) (.abort (.var x)) r :=
  ⟨rfl, round_abort_ne x r⟩

-- A call in the left arm. The right arm jumps straight to the same exit.
example (f : S.EOp) (x : Var Γ (.sum (S.esrc f) (S.etrg f))) (ℓ : Var L (S.etrg f)) :
    let r := Rgn.case (ε := .pure) (.var x)
      (.let_ (.eop f (.var .z)) (.br ℓ (.var .z))) (.br ℓ (.var .z))
    round r = r :=
  round_eq (.case x (.eop f .z (.br ℓ _)) (.br ℓ _))

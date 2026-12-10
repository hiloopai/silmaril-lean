module

public import Silmaril.Logic.Lem.ToIsabelle.Institution

@[expose] public section

/-! # Compare two open Lem terms in one Isabelle/HOL signature -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}
    (s t : Term F Γ a)

/-- The first occurrence on the right follows the last one on the left. -/
def pairFrame : Frame F n :=
  ⟨Lem.ToHOL.Equation.layout s t, Lem.ToHOL.Equation.binding s t⟩

theorem fits_left : (pairFrame s t).Fits 0 s where
  locals := (Lem.ToHOL.Equation.fits s t).covers
  body _ h := Lem.ToHOL.makeLayout_covers (List.mem_append_right _ (List.mem_append_left _ h))
  globals j r h := by
    simp only [pairFrame, Lem.ToHOL.Equation.binding, Nat.zero_add,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem fits_right : (pairFrame s t).Fits (Lem.ToHOL.refs s).length t where
  locals := (fits_left s t).locals
  body _ h := Lem.ToHOL.makeLayout_covers (List.mem_append_right _ (List.mem_append_right _ h))
  globals j r h := by
    simp only [pairFrame, Lem.ToHOL.Equation.binding,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, h]

def comparison : family.Assertion F :=
  family.atBinding (pairFrame s t).binding ((fits_left s t).equation (fits_right s t))

theorem comparison_iff {T : TypeModel} (M : Model F) :
    family.holds ⟨T, M⟩ (comparison s t) ↔
      ∀ δ xs, s.eval M δ xs = t.eval M δ xs :=
  forall_congr' fun δ => (fits_left s t).valid_equation_iff M δ (fits_right s t)

end Silmaril.Logic.Lem.ToIsabelle

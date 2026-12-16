module

public import Silmaril.SSA.FreydInstitution.Terms
public import Silmaril.SSA.CalculusInstitution.Inlined

/-! # Native equations with each endpoint taken modulo the source rules -/

@[expose] public section
namespace Silmaril.SSA.FreydInstitution

open CategoryTheory _root_.SSA CalculusInstitution

variable {S T : Sig}

abbrev directQ : Language Sig where
  Judgment := (direct .imp).Judgment
  Term j := DirectClass j.1 j.2

abbrev labelQ : Language Sig where
  Judgment := labels.Judgment
  Term j := LabelClass j.1 j.2.1 j.2.2

abbrev encoded : Language Sig where
  Judgment := labels.Judgment
  Term j := CodeClass j.1 j.2.1 j.2.2

def quoteDirect (e : Equation (direct .imp) S) : Equation directQ S :=
  ⟨e.judgment, ⟦e.lhs⟧, ⟦e.rhs⟧⟩

def quoteLabel (e : Equation labels S) : Equation labelQ S :=
  ⟨e.judgment, ⟦e.lhs⟧, ⟦e.rhs⟧⟩

/-- D on both endpoints, retaining the judgment. -/
def equations (S : Sig) : Equation labelQ S ≃ Equation encoded S where
  toFun e := ⟨e.judgment, codeEquiv _ _ _ e.lhs, codeEquiv _ _ _ e.rhs⟩
  invFun e := ⟨e.judgment, (codeEquiv _ _ _).symm e.lhs, (codeEquiv _ _ _).symm e.rhs⟩
  left_inv e := by cases e; simp
  right_inv e := by cases e; simp

def single (e : Equation directQ S) : Equation encoded S :=
  ⟨(e.judgment.1, .arr e.judgment.2, .reg), e.lhs, e.rhs⟩

def forget (e : Equation encoded S) : Equation directQ S :=
  ⟨(e.judgment.2.2.ext e.judgment.1, e.judgment.2.1.erase), e.lhs, e.rhs⟩

def directMap (f : SigMap S T) (e : Equation directQ S) : Equation directQ T :=
  ⟨(f.ctx e.judgment.1, f.ty e.judgment.2),
    Quotient.map f.tm (fun _ _ h => Freyd.map_eqv f h) e.lhs,
    Quotient.map f.tm (fun _ _ h => Freyd.map_eqv f h) e.rhs⟩

def labelMap (f : SigMap S T) (e : Equation labelQ S) : Equation labelQ T :=
  ⟨(f.ctx e.judgment.1, f.lty e.judgment.2.1, f.cty e.judgment.2.2),
    mapLabel f e.lhs, mapLabel f e.rhs⟩

def encodedMap (f : SigMap S T) (e : Equation encoded S) : Equation encoded T :=
  ⟨(f.ctx e.judgment.1, f.lty e.judgment.2.1, f.cty e.judgment.2.2),
    mapEncoded f e.lhs, mapEncoded f e.rhs⟩

theorem direct_onto : Function.Surjective (quoteDirect (S := S)) := by
  rintro ⟨j,a,b⟩
  exact Quotient.inductionOn₂ a b (fun x y => ⟨⟨j,x,y⟩, rfl⟩)

theorem label_onto : Function.Surjective (quoteLabel (S := S)) := by
  rintro ⟨j,a,b⟩
  exact Quotient.inductionOn₂ a b (fun x y => ⟨⟨j,x,y⟩, rfl⟩)

theorem equations_natural (f : SigMap S T) (e : Equation labelQ S) :
    equations T (labelMap f e) = encodedMap f (equations S e) :=
  congrArg₂ (Equation.mk _) (codeEquiv_natural f e.lhs) (codeEquiv_natural f e.rhs)

def directAction : Action directQ where
  map := directMap
  map_id e := by
    obtain ⟨a, rfl⟩ := direct_onto e
    exact congrArg quoteDirect (SigMap.equation_id a)
  map_comp f g e := by
    obtain ⟨a, rfl⟩ := direct_onto e
    exact congrArg quoteDirect (SigMap.equation_comp f g a)

def labelAction : Action labelQ where
  map := labelMap
  map_id e := by
    obtain ⟨a, rfl⟩ := label_onto e
    exact congrArg quoteLabel (SigMap.labelEquation_id a)
  map_comp f g e := by
    obtain ⟨a, rfl⟩ := label_onto e
    exact congrArg quoteLabel (SigMap.labelEquation_comp f g a)

def encodedAction : Action encoded where
  map := encodedMap
  map_id e := by
    obtain ⟨a, rfl⟩ := (equations _).surjective e
    exact (equations_natural _ a).symm.trans (congrArg (equations _) (labelAction.map_id a))
  map_comp f g e := by
    obtain ⟨a, rfl⟩ := (equations _).surjective e
    rw [← equations_natural, ← equations_natural, ← equations_natural]
    exact congrArg (equations _) (labelAction.map_comp f g a)

/-- The original Freyd translations on equation classes. -/
def C (e : Equation directQ S) := (equations S).symm (single e)
def D (e : Equation labelQ S) := forget (equations S e)

theorem quote_C (e : Equation (direct .imp) S) :
    quoteLabel (toLabel S e) = C (quoteDirect e) := rfl

theorem quote_D (e : Equation labels S) :
    quoteDirect (toDirect S e) = D (quoteLabel e) := rfl

theorem forget_single (e : Equation directQ S) : forget (single e) = e := rfl

theorem D_C (e : Equation directQ S) : D (C e) = e := by
  rw [D, C, Equiv.apply_symm_apply, forget_single]

end Silmaril.SSA.FreydInstitution

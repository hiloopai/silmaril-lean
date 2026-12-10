module

public import Silmaril.Logic.Isabelle.Institution.Thms
public import Silmaril.Logic.Institution.AxiomFamily.Lattice.Thms

@[expose] public section

/-! # Inclusion of Isabelle axiom schemas and their typed instances -/

namespace Silmaril.Logic.Isabelle

open CategoryTheory Institution

/-- Taking well-typed instances commutes with arbitrary meets and joins of
sets of Pure formulas. Ill-formed formulas may be invisible at every signature. -/
def instancesHom : CompleteLatticeHom (Set Pure.Formula) Axioms where
  toFun P := instances (· ∈ P)
  map_sSup' X := Subfunctor.ext <| funext fun S => by
    rw [sSup_image, sSup_eq_iSup]
    simp_rw [Subfunctor.iSup_obj]
    exact map_iSup₂ (CompleteLatticeHom.setPreimage (Subtype.val : Pure.Sentence S → _)) _
  map_sInf' X := Subfunctor.ext <| funext fun S => by
    rw [sInf_image, sInf_eq_iInf]
    simp_rw [Subfunctor.iInf_obj]
    exact map_iInf₂ (CompleteLatticeHom.setPreimage (Subtype.val : Pure.Sentence S → _)) _

/-- Two closed instances of the HOL schemas at every signature. -/
def HOL.judgmentTests : Axioms where
  obj S := {HOL.truthTest S, HOL.reflectionTest S}
  map _ _ := by
    rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr rfl

end Silmaril.Logic.Isabelle

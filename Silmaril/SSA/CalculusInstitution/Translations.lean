module

public import Silmaril.SSA.CalculusInstitution.Freyd
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms

/-! # Institution comorphisms for Krishnaswami's C and D translations -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory Opposite _root_.SSA Silmaril.Logic.Institution

universe w v u i

/-- Use the dispatch continuation for a single result. An arbitrary continuation
need not reflect equality. -/
def toLabel {ε : Eff} (S : Sig) (e : Equation (direct ε) S) : Equation labels S :=
  let l := LTy.arr e.judgment.2
  let k := LTm.dispatch l (.var .z) .stoup
  ⟨(e.judgment.1, l, .reg), e.lhs.C k, e.rhs.C k⟩

/-- A label takes a further argument. A region does not. -/
def toDirect (S : Sig) (e : Equation labels S) : Equation (direct .imp) S :=
  ⟨(e.judgment.2.2.ext e.judgment.1, e.judgment.2.1.erase), e.lhs.D, e.rhs.D⟩

namespace Freyd

variable {H : Type i} (b : H → World.{w, v, u})

theorem holds_C (ε : Eff) (S : Sig) (M : (lab.inFamily b).models.obj (op S))
    (e : Equation (direct ε) S) :
    (lab.inFamily b).Holds M (toLabel S e) ↔ ((iter ε).inFamily b).Holds M e := by
  let I := M.as.2
  exact iff_of_eq (congrArg₂ Eq (I.interpL_C_dispatch (.arr e.judgment.2) e.lhs)
    (I.interpL_C_dispatch (.arr e.judgment.2) e.rhs))

theorem holds_D (S : Sig) (M : (lab.inFamily b).models.obj (op S))
    (e : Equation labels S) :
    ((iter .imp).inFamily b).Holds M (toDirect S e) ↔ (lab.inFamily b).Holds M e := by
  rcases e with ⟨⟨Γ, L, P⟩, t, t'⟩
  cases P <;> exact iff_of_eq (congrArg₂ Eq (M.as.2.interp_D t) (M.as.2.interp_D t'))

def C (ε : Eff) : Inst.CoHom ((iter ε).inFamily b).inst (lab.inFamily b).inst :=
  Semantics.comorphism _ _ toLabel (𝟙 _) (holds_C b ε)

def D : Inst.CoHom (lab.inFamily b).inst ((iter .imp).inFamily b).inst :=
  Semantics.comorphism _ _ toDirect (𝟙 _) (holds_D b)

/-- Both translations preserve and reflect consequence with arbitrary premises. -/
theorem entails_C (ε : Eff) (S : Sig) (Γ : Set (Sentence (direct ε) S))
    (p : Sentence (direct ε) S) :
    (((iter ε).inFamily b).room S).Entails Γ p ↔
      ((lab.inFamily b).room S).Entails (Sentence.translate toLabel '' Γ) (p.translate toLabel) :=
  Corridor.entails_map_iff ((C b ε).ρ.app S) (fun M => ⟨M, rfl⟩) Γ p

theorem entails_D (S : Sig) (Γ : Set (Sentence labels S)) (p : Sentence labels S) :
    ((lab.inFamily b).room S).Entails Γ p ↔
      (((iter .imp).inFamily b).room S).Entails
        (Sentence.translate toDirect '' Γ) (p.translate toDirect) :=
  Corridor.entails_map_iff ((D b).ρ.app S) (fun M => ⟨M, rfl⟩) Γ p

/-- Subsumption changes the effect index but retains the computation denotation. -/
def up (S : Sig) (e : Equation (direct .pure) S) : Equation (direct .imp) S :=
  ⟨e.judgment, e.lhs.up, e.rhs.up⟩

def subsumption : Inst.CoHom ((iter .pure).inFamily b).inst ((iter .imp).inFamily b).inst :=
  Semantics.comorphism _ _ up (𝟙 _) fun _ M e =>
    iff_of_eq (congrArg₂ Eq
      ((M.as.2.interp_up e.lhs).trans (M.as.2.interp_pure e.lhs).symm)
      ((M.as.2.interp_up e.rhs).trans (M.as.2.interp_pure e.rhs).symm))

/-- Equality in the value category implies equality of the pure computations.
The converse can require a faithful pure embedding. -/
theorem pure_implies_iter {S : Sig} (M : ((pure.inFamily b).room S).Mod)
    (p : Sentence (direct .pure) S) (h : ((pure.inFamily b).room S).Sat M p) :
    (((iter .pure).inFamily b).room S).Sat M p := by
  let I := restrict p.link M.as.2
  exact (I.interp_pure p.equation.lhs).trans
    ((congrArg (b M.as.1).K.pure h).trans (I.interp_pure p.equation.rhs).symm)

end Freyd

end Silmaril.SSA.CalculusInstitution

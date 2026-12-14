module

public import Silmaril.Calculi.Forth.ForspBridge.Views.Thms

/-! # Projecting the span of institutions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge
open CategoryTheory Silmaril.Logic.Institution
open Institution (System finite)

variable {I O : System → Type} {Z : System → Type*}
variable (v : ∀ t : System, finite.Result t → Z t → Prop) (pack : ∀ t, Z t → I t × O t)

/-- Only satisfaction changes. In particular the public alphabet maps,
sentence translations and reducts are those of the original span. -/
def projectedClassic : ClassicInstitution.{1, 0, 0, 1, 1} Vocabulary :=
  { ClassicInstitution.ofRoomFunctor rooms with
    Sat := fun _ M φ => (M.as.projectHost (v _) (pack _)).Sat φ
    satisfaction := fun σ M φ => by
      change _ ↔ ((M.as.reduct σ).projectHost (v M.as.guest.target) (pack M.as.guest.target)).Sat φ
      rw [Model.projectHost_reduct]
      exact ForspCategory.Model.satisfaction _ _ _ }

def projectedInstitution : Inst.{1, 0, 0, 1, 1} where
  Sign := Vocabulary
  I := (projectedClassic v pack).toRoomFunctor

/-- Compiling both sides of a sentence compares exactly the projected observations. -/
def projectedToForth (hi : ∀ t, Function.Injective (pack t)) :
    Inst.Hom (projectedInstitution v pack) (finite.project v).institution where
  Φ := alphabets
  η.app _ := ⟨sentence, Discrete.functor (fun M => Discrete.mk M.guest),
    fun M φ => M.as.projected_sat_iff v (pack _) (hi _) φ⟩
  η.naturality _ _ σ := Corridor.ext (sentence_natural σ) (Discrete.functor_ext fun _ => rfl)

/-- The other leg supplies a native Forsp model with the projected view. -/
def projectedToForsp : Inst.Hom (projectedInstitution v pack) ForspCategory.institution where
  Φ := signatures
  η.app _ := ⟨id, Discrete.functor (fun M => Discrete.mk (M.projectHost (v _) (pack _))),
    fun _ _ => Iff.rfl⟩
  η.naturality _ _ σ := Corridor.ext rfl (Discrete.functor_ext fun M =>
    congrArg Discrete.mk (Model.projectHost_reduct M v (pack _) σ).symm)

end Silmaril.Calculi.Forth.ForspBridge

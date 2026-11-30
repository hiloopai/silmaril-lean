module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Category.Defs
public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Category

/-! The varying-signature Φ institution and the realized CF comparison. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex

open CategoryTheory Silmaril.Logic.Institution
open CF.Institution (Profile SourceSentence sourceModel)
open Silmaril.MLIR.Pure (Eval OpSignature)

variable {B : Profile} {Op Op' Op'' : OpSignature}
variable {S T U : Signature}

@[simp] theorem Sentence.map_id (s : Sentence B Op) : s.map (fun op => op) = s :=
  Proofs.sentence_map_id s

theorem Sentence.map_comp (f : OpcodeHom Op Op') (g : OpcodeHom Op' Op'') (s : Sentence B Op) :
    s.map (fun op => g (f op)) = (s.map f).map g :=
  Proofs.sentence_map_comp f g s

@[simp] theorem Model.reduct_id (m : Model S) : m.reduct (𝟙 S) = m := rfl

theorem Model.reduct_comp (f : S ⟶ T) (g : T ⟶ U) (m : Model U) :
    m.reduct (f ≫ g) = (m.reduct g).reduct f := rfl

/-- Running a relabelled sentence in a target evaluator agrees with running the
original sentence in its primitive reduct. -/
theorem Sentence.satisfaction (f : OpcodeHom Op Op') (eval : Eval Op') (s : Sentence B Op) :
    (s.map f).Holds eval ↔ s.Holds (reduct f eval) :=
  Proofs.satisfaction f eval s

def corridor (B : Profile) (f : S ⟶ T) : room B S ⟶ room B T :=
  ⟨Sentence.map f.opcode, reductFunctor f, fun m s => s.satisfaction f.opcode m.as.val⟩

theorem corridor_id (B : Profile) (S : Signature) : corridor B (𝟙 S) = 𝟙 (room B S) :=
  Room.hom_ext (funext Sentence.map_id) (Discrete.functor_ext fun _ => rfl)

theorem corridor_comp (B : Profile) (f : S ⟶ T) (g : T ⟶ U) :
    corridor B (f ≫ g) = corridor B f ≫ corridor B g :=
  Room.hom_ext (funext (Sentence.map_comp f.opcode g.opcode)) (Discrete.functor_ext fun _ => rfl)

/-- The Φ institution over typed opcodes and their admitted total evaluators. -/
def inst (B : Profile) : Inst.{1, 0, 0, 0, 0} where
  Sign := Signature
  I := ⟨room B, corridor B, corridor_id B, corridor_comp B⟩

variable {A C : Emission}

/-- Compatibility with the CF evaluator is preserved by primitive reduct. -/
theorem Emission.interprets_reduct (f : A ⟶ C) {eval : Eval C.op}
    (agrees : Interprets C.source C.emit eval) : Interprets A.source A.emit (reduct f.opcode eval) :=
  Proofs.interprets_reduct f agrees

def Emission.targetMap (f : A ⟶ C) : A.target ⟶ C.target :=
  ⟨f.opcode, fun m => Emission.interprets_reduct f m.property⟩

/-- Project to the varying Φ signature with the model class induced by each emission. -/
def Emission.targetFunctor : Emission ⥤ Signature where
  obj := Emission.target
  map := Emission.targetMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Base change of the realized CF source institution along the source projection. -/
def sourceInst (B : Profile) : Inst.{1, 0, 0, 0, 0} where
  Sign := Emission
  I := Emission.sourceFunctor ⋙ (CF.Institution.sourceInst B).I

/-- The Φ runner in any matched evaluator agrees with the realized CF source model. -/
theorem satisfaction_translation (m : Model A.target) (s : SourceSentence B A.source.left) :
    (translate A.emit s).Holds m.val ↔ s.val.Holds (sourceModel A.source) :=
  Proofs.satisfaction_translation m s

def compare (B : Profile) (A : Emission) : CF.Institution.sourceRoom B A.source ⟶ room B A.target :=
  ⟨translate A.emit, Discrete.functor fun _ => Discrete.mk (), fun m s => satisfaction_translation m.as s⟩

theorem compare_natural (B : Profile) (f : A ⟶ C) :
    CF.Institution.sourceCorridor B f.source ≫ compare B C =
      compare B A ≫ corridor B (Emission.targetMap f) :=
  Room.hom_ext (funext fun s => (translate_map f.realizes s).symm) (Discrete.functor_ext fun _ => rfl)

/-- The varying-signature comorphism for the admitted realized CF source. -/
def comorphism (B : Profile) : Inst.CoHom (sourceInst B) (inst B) where
  Φ := Emission.targetFunctor
  ρ := { app := compare B, naturality := fun _ _ f => compare_natural B f }

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex

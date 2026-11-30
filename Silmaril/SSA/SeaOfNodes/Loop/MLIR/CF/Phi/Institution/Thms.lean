module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Defs
public import Silmaril.SSA.SeaOfNodes.Loop.Institution.CFTheta.Thms
import Silmaril.SSA.SeaOfNodes.Diamond.Institution.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Correspondence

/-! The finite return and satisfaction laws for the explicit Φ runner. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution

open CategoryTheory Silmaril.Logic.Institution
open CF.Institution (Profile SourceSentence sourceModel sourceRoom sourceCorridor sourceInst)
open Diamond.Institution (reduct)
open SeaOfNodes.MLIR (Word sourceInputs)
open Silmaril.MLIR.Arith (Env Width)

variable {B : Profile} {S T : CF.Institution.Signature}
variable {P Q : Diamond.Institution.Signature.{0, 0} Width}

@[simp] theorem translateProgram_id (T : CF.Institution.Signature)
    (p : Loop.Institution.Program T.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) :
    translateProgram T (p.map (𝟙 T.left)) oneLatch = translateProgram T p oneLatch :=
  Proofs.translateProgram_id T p oneLatch

/-- Both legs produce the same graph and checked Φ rows, so they run identically
at each input and each block fuel. -/
theorem translateProgram_comp (h : P ⟶ Q) (k : Q ⟶ T.left)
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) :
    translateProgram T (p.map (h ≫ k)) oneLatch = translateProgram T ((p.map h).map k) oneLatch :=
  Proofs.translateProgram_comp h k p oneLatch

theorem translateProgram_run_comp (h : P ⟶ Q) (k : Q ⟶ T.left)
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (fuel : Nat) :
    (translateProgram T (p.map (h ≫ k)) oneLatch).rows.run input fuel =
      (translateProgram T ((p.map h).map k) oneLatch).rows.run input fuel :=
  congrArg (fun q : TargetProgram B => q.rows.run input fuel) (translateProgram_comp h k p oneLatch)

/-- Realization-preserving relabelling yields the same explicit Φ sentence. -/
theorem translate_map (f : S ⟶ T) (s : SourceSentence B S.left) :
    translate T (s.map f.left) = translate S s := by
  change lowerSentence ((s.map f.left).map T.hom) = lowerSentence (s.map S.hom)
  rw [← SourceSentence.map_comp, Over.w f]

theorem translate_comp (h : P ⟶ Q) (k : Q ⟶ T.left) (s : SourceSentence B P) :
    translate T (s.map (h ≫ k)) = translate T ((s.map h).map k) :=
  congrArg (translate T) (s.map_comp h k)

theorem translateProgram_returns (S : CF.Institution.Signature)
    (p : Loop.Institution.Program S.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    (translateProgram S p oneLatch).Returns input value ↔ p.graph.Returns (sourceModel S) (sourceInputs input) value :=
  Proofs.translateProgram_returns S p oneLatch input value

/-- After opcode relabelling, each finite Φ return observes the original
program in the reduct of the target's interpreted word primitives. -/
theorem translateProgram_returns_reduct (h : P ⟶ T.left)
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    (translateProgram T (p.map h) oneLatch).Returns input value ↔
      p.graph.Returns (reduct h (sourceModel T)) (sourceInputs input) value :=
  Proofs.translateProgram_returns_reduct h p oneLatch input value

/-- Two successive relabellings observe native returns in the two successive reducts. -/
theorem translateProgram_returns_comp (h : P ⟶ Q) (k : Q ⟶ T.left)
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    (translateProgram T ((p.map h).map k) oneLatch).Returns input value ↔
      p.graph.Returns (reduct h (reduct k (sourceModel T))) (sourceInputs input) value := by
  rw [← translateProgram_comp h k p oneLatch]
  exact translateProgram_returns_reduct (h ≫ k) p oneLatch input value

/-- Agreement of the interpreted primitives along the map transports every
finite Φ return, at the same typed input and returned word. -/
theorem translateProgram_returns_map (h : S.left ⟶ T.left)
    (compatible : reduct h (sourceModel T) = sourceModel S)
    (p : Loop.Institution.Program S.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    (translateProgram T (p.map h) oneLatch).Returns input value ↔
      (translateProgram S p oneLatch).Returns input value :=
  Proofs.translateProgram_returns_map h compatible p oneLatch input value

/-- Both admitted sentence forms transport through the Φ return relation. -/
theorem satisfaction_reduct (h : P ⟶ T.left) (s : SourceSentence B P) :
    (translate T (s.map h)).Holds ↔ s.val.Holds (reduct h (sourceModel T)) :=
  Proofs.satisfaction_reduct h s

theorem satisfaction_induced (S : CF.Institution.Signature) (s : SourceSentence B S.left) :
    (translate S s).Holds ↔ s.val.Holds (sourceModel S) := by
  simpa only [CF.Institution.SourceSentence.map_id, Diamond.Institution.reduct_id] using
    (satisfaction_reduct (T := S) (𝟙 S.left) s)

/-- The relabelled Φ sentence and the original CF sentence agree if the
target primitive model reduces to the original interpreted primitive model. -/
theorem cf_satisfaction_map (h : S.left ⟶ T.left)
    (compatible : reduct h (sourceModel T) = sourceModel S) (s : SourceSentence B S.left) :
    (translate T (s.map h)).Holds ↔ (CF.Institution.translate S s).Holds := by
  rw [satisfaction_reduct, compatible, CF.Institution.satisfaction_induced]

/-- For the CF-realized signature maps of `CFTheta`, the explicit Φ leg
also preserves and reflects satisfaction against the relabelled θ sentence. -/
theorem theta_satisfaction_map (f : S ⟶ T) (s : SourceSentence B S.left)
    (m : Loop.Theta.Institution.Admissible.Model.{0, 0, 0} T.left)
    (compatible : m.extract = sourceModel T) :
    (translate T (s.map f.left)).Holds ↔
      ((Loop.Theta.Institution.translate s.val).map (Loop.Theta.Institution.signatureMap f.left)).Holds m.runtime :=
  ((satisfaction_induced T _).trans (CF.Institution.satisfaction_induced T _).symm).trans
    (Loop.Institution.CFTheta.satisfaction_map f s m compatible)

/-- Reindex the admitted Φ sentence twice and compare it with the original native
sentence in the model extracted from the two actual θ reducts. -/
theorem theta_satisfaction_comp (h : P ⟶ Q) (k : Q ⟶ T.left) (s : SourceSentence B P)
    (m : Loop.Theta.Institution.Admissible.Model.{0, 0, 0} T.left)
    (compatible : m.extract = sourceModel T) :
    (translate T ((s.map h).map k)).Holds ↔
      s.val.Holds ((m.reduct k).reduct h).extract := by
  rw [← translate_comp, satisfaction_reduct, ← m.reduct_comp, m.extract_reduct, compatible]

@[expose] def targetInst (B : Profile) : Inst.{0, 0, 0, 0, 0} :=
  Syntactic.oneSignature (targetRoom B)

@[expose] def compare (B : Profile) (S : CF.Institution.Signature) : sourceRoom B S ⟶ targetRoom B :=
  ⟨translate S, 𝟭 _, fun _ s => satisfaction_induced S s⟩

theorem compare_natural (B : Profile) (f : S ⟶ T) :
    sourceCorridor B f ≫ compare B T = compare B S ≫ 𝟙 (targetRoom B) :=
  Room.hom_ext (funext (translate_map f)) rfl

/-- The admitted realized source institution compares with the fixed explicit Φ interpreter. -/
@[expose] def comorphism (B : Profile) : Inst.CoHom (sourceInst B) (targetInst B) where
  Φ := (Functor.const CF.Institution.Signature).obj (Discrete.mk ())
  ρ := { app := compare B, naturality := fun _ _ f => compare_natural B f }

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution

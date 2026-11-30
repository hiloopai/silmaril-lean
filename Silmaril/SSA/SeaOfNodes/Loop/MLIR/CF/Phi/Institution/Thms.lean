module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Defs
public import Silmaril.SSA.SeaOfNodes.Loop.Institution.CFTheta.Thms
import Silmaril.SSA.SeaOfNodes.Diamond.Institution.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Correspondence

/-! The finite return and satisfaction laws for the explicit Φ runner. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution

open CategoryTheory
open CF.Institution (Profile SourceSentence sourceModel)
open Diamond.Institution (reduct)
open SeaOfNodes.MLIR (Word sourceInputs)
open Silmaril.MLIR.Arith (Env Width)

variable {B : Profile} {S T : CF.Institution.Signature} {P : Diamond.Institution.Signature.{0, 0} Width}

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

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution

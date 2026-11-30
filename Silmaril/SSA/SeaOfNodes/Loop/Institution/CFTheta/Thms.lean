module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Institution.Thms
public import Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible.Thms

/-! Satisfaction of the CF and numbered θ translations factors through the
same native loop model under typed opcode change. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.Institution.CFTheta

open CategoryTheory
open MLIR.CF.Institution (Profile SourceSentence sourceModel)
open Theta.Institution.Admissible (Model)

variable {B : Profile} {S T : MLIR.CF.Institution.Signature}

/-- If the θ primitives agree with the concrete CF realization at the target
signature, extraction from the actual RVSDG reduct gives the native reduct
of that CF model. The latter is `sourceModel S` by `MLIR.CF.Institution.model_reduct`. -/
theorem extract_reduct (f : S ⟶ T) (m : Model.{0, 0, 0} T.left)
    (compatible : m.extract = sourceModel T) :
    (m.reduct f.left).extract = Diamond.Institution.reduct f.left (sourceModel T) := by
  rw [Theta.Institution.Admissible.Model.extract_reduct, compatible]

/-- CF satisfaction after typed relabelling factors through the native model
extracted from the actual θ reduct. -/
theorem cf_satisfaction_map (f : S ⟶ T) (s : SourceSentence B S.left)
    (m : Model.{0, 0, 0} T.left) (compatible : m.extract = sourceModel T) :
    (MLIR.CF.Institution.translate T (s.map f.left)).Holds ↔ s.val.Holds (m.reduct f.left).extract := by
  rw [extract_reduct f m compatible, MLIR.CF.Institution.satisfaction_induced]
  exact s.val.satisfaction f.left (sourceModel T)

/-- At compatible target models, relabelling then lowering to CF and lowering
then relabelling numbered θ agree on partial equations and universal termination. -/
theorem satisfaction_map (f : S ⟶ T) (s : SourceSentence B S.left)
    (m : Model.{0, 0, 0} T.left) (compatible : m.extract = sourceModel T) :
    (MLIR.CF.Institution.translate T (s.map f.left)).Holds ↔
      ((Theta.Institution.translate s.val).map (Theta.Institution.signatureMap f.left)).Holds m.runtime :=
  (cf_satisfaction_map f s m compatible).trans
    (Theta.Institution.Admissible.satisfaction_map f.left s.val m).symm

end Silmaril.SSA.SeaOfNodes.Loop.Institution.CFTheta

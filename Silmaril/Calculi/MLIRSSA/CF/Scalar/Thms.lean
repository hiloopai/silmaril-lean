module

public import Silmaril.Calculi.MLIRSSA.CF.Scalar.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.CF.Scalar.Comparison

@[expose] public section

namespace Silmaril.MLIRSSA.CF.Scalar

open SSA.SeaOfNodes.Loop.MLIR.CF.Institution (Profile TargetSentence targetInst sourceInst)
open CategoryTheory Logic.Institution

variable (p : Presentation) {B : Profile}

/-- Both partial equations and universal termination are preserved and reflected. -/
theorem satisfaction (s : TargetSentence B) : holds (translate p s) ↔ s.Holds :=
  Proofs.MLIRSSA.CF.Scalar.satisfaction p s

/-- A matched-model comparison out of the library's registered scalar CF institution. -/
noncomputable def compare (B : Profile) :
    Inst.CoHom (targetInst B) (Syntactic.oneSignature (room p B)) :=
  Syntactic.oneSignatureMap ⟨translate p, 𝟭 _, fun _ s => satisfaction p s⟩

/-- The existing Sea-of-Nodes translation followed by the SSA comparison. -/
noncomputable def fromSource (B : Profile) :
    Inst.CoHom (sourceInst B) (Syntactic.oneSignature (room p B)) :=
  (SSA.SeaOfNodes.Loop.MLIR.CF.Institution.comorphism B).comp (compare p B)

end Silmaril.MLIRSSA.CF.Scalar

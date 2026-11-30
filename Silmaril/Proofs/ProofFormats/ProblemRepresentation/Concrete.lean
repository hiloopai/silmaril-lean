module

public import Silmaril.ProofFormats.ProblemRepresentation.Concrete.Defs
public import Silmaril.Logic.SAT.CNF.Thms

public section

namespace Silmaril.Proofs.ProofFormats.ProblemRepresentation

open Silmaril.Logic.SAT
open Silmaril.ProofFormats.ProblemRepresentation

theorem decodeStream_write (f : CNF) (valid : ∀ clause ∈ f, (0 : Int) ∉ clause) :
    Dimacs.decodeStream? (Silmaril.Logic.SAT.Dimacs.write f) = some f := by
  simp [Dimacs.decodeStream?, Silmaril.Logic.SAT.Dimacs.read_write valid]

end Silmaril.Proofs.ProofFormats.ProblemRepresentation

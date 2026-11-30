module

public import Silmaril.Logic.ATP.Superposition.Example.Defs
public import Silmaril.Logic.ATP.Superposition.Thms
import Silmaril.Proofs.Logic.ATP.Superposition.Example

@[expose] public section

namespace Silmaril.Logic.ATP.Superposition.Example

/-- The mixed clause retains sign, input order, and repeated predicate occurrences. -/
theorem decode_mixed : decode mixed = some [.pos p, .neg (.eq (f x) x), .pos p] := rfl

/-- A conjunction of equations is outside the accepted matrix grammar. -/
theorem decode_and : decode (.and identity identity) = none := rfl

/-- Replay the two inferences, validating their citations and ordered unit guards. -/
theorem lines_valid :
    (calculus gt).LinesValid [unitEquality, disequality] [] lines :=
  Proofs.Logic.ATP.Superposition.Example.lines_valid

/-- The refutation proves the theoremhood query in the original FOL room. -/
theorem problem_valid : problem.Valid :=
  Proofs.Logic.ATP.Superposition.Example.problem_valid

end Silmaril.Logic.ATP.Superposition.Example

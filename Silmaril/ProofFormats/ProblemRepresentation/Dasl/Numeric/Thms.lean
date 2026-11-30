module

public import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric.Defs
public import Silmaril.ProofFormats.ProblemRepresentation.Thms
public import Silmaril.Logic.LinArith.Optimization.Thms
import Silmaril.ProofFormats.DaslSyntax.Thms
import Silmaril.Proofs.ProofFormats.ProblemRepresentation.Dasl.Numeric

public section

namespace Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric

open Silmaril.Formats.Dasl (Value)
open Silmaril.Logic.LinArith
open Silmaril.Logic.Smt (SE)

theorem readForm_problemForm (domain : Domain) (p : Problem) :
    readForm? domain (problemForm domain p) = some p :=
  Proofs.ProofFormats.ProblemRepresentation.Dasl.Numeric.readForm_problemForm domain p

/-- Recovery preserves the ordered sparse entries, rational scales and objective. -/
theorem read_write (domain : Domain) (policy : DaslSyntax.Placement) (p : Problem) :
    read? domain (write domain policy p) = some p := by
  simp [read?, write, DaslSyntax.read_render, readForm_problemForm]

theorem Problem.toSource_ofSource (p : Optimization.Problem) : (ofSource p).toSource = p := by
  cases p
  simp [ofSource, toSource, List.map_map, Function.comp_def]

theorem decodeSource_write (domain : Domain) (policy : DaslSyntax.Placement) (p : Optimization.Problem) :
    decodeSource? domain (write domain policy (Problem.ofSource p)) = some p := by
  simp [decodeSource?, read_write, Problem.toSource_ofSource]

theorem decodeMinimization_of_read (domain : Domain) {value : Value} {p : Problem}
    (h : read? domain value = some p) : decodeMinimization? domain value = some (domain.minimization p) := by
  simp [decodeMinimization?, h]

theorem lp_satisfies_iff (p : Problem) (x : ℕ → ℚ) :
    p.toSource.lp.satisfies x ↔ ∀ row ∈ p.rows, row.Satisfies x :=
  Proofs.ProofFormats.ProblemRepresentation.Dasl.Numeric.lp_satisfies_iff p x

theorem ilp_satisfies_iff (p : Problem) (x : Integer.Assignment) :
    p.toSource.ilp.satisfies x ↔ ∀ row ∈ p.rows, row.Satisfies x.toRat :=
  Proofs.ProofFormats.ProblemRepresentation.Dasl.Numeric.ilp_satisfies_iff p x

/-- The source API supplies witnesses in both directions with equal objective values. -/
def Domain.translation (domain : Domain) (p : Problem) :
    (domain.minimization p).Translation (domain.standard p.toSource.toStandard) :=
  match domain with
  | .lp => p.toSource.lpTranslation
  | .ilp => p.toSource.ilpTranslation

theorem decodeStandard_of_read (domain : Domain) {value : Value} {p : Problem}
    (h : read? domain value = some p) :
    ∃ source, decodeMinimization? domain value = some source ∧
      Nonempty (source.Translation (domain.standard p.toSource.toStandard)) :=
  ⟨_, decodeMinimization_of_read domain h, ⟨domain.translation p⟩⟩

theorem placement_equiv (domain : Domain) (first second : DaslSyntax.Placement) (p : Problem) :
    (per domain).rel (write domain first p) (write domain second p) :=
  ⟨p, read_write domain first p, read_write domain second p⟩

theorem per_dom (domain : Domain) (value : Value) :
    (per domain).Dom value ↔ ∃ p, read? domain value = some p :=
  Formats.PER.ofDecoder_dom _ _

theorem refines_preorder (domain : Domain) :
    IsPreorderOn (per domain).Dom (refines domain) :=
  decodedRefines_preorder _ _

end Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric

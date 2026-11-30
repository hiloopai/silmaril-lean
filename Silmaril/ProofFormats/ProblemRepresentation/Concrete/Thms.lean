module

public import Silmaril.ProofFormats.ProblemRepresentation.Concrete.Defs
public import Silmaril.ProofFormats.ProblemRepresentation.Thms
public import Silmaril.Logic.SAT.LRAT.Thms
public import Silmaril.Logic.Smt.Lra.Script.Thms
import Silmaril.Proofs.ProofFormats.ProblemRepresentation.Concrete

public section

namespace Silmaril.ProofFormats.ProblemRepresentation

namespace Dimacs

open Silmaril.Logic.SAT

theorem decodeStream_write (f : CNF) (valid : ∀ clause ∈ f, (0 : Int) ∉ clause) :
    decodeStream? (Silmaril.Logic.SAT.Dimacs.write f) = some f :=
  Proofs.ProofFormats.ProblemRepresentation.decodeStream_write f valid

/-- Appending clauses strengthens a problem in the same assignment space. -/
theorem append_refines (f g : CNF) : Refines (holds (f ++ g)) (holds f) :=
  fun _ h => CNF.eval_of_append h

/-- The unchanged LRAT trace can be replayed when both inputs decode to the
same ordered clause database. Its checker soundness is independent of the PER. -/
theorem lrat_replay {a b : String} {f g : CNF} {trace : List LRAT.Step}
    (h : per.rel a b) (ha : parse? a = some f) (hb : parse? b = some g)
    (accepted : LRAT.check f trace = true) : LRAT.check g trace = true := by
  obtain ⟨_, h₁, h₂⟩ := h
  exact (Option.some.inj (ha.symm.trans (h₁.trans (h₂.symm.trans hb)))) ▸ accepted

end Dimacs

namespace Smt

open Silmaril.Logic.Smt.Lra

/-- The existing reader validates command order, declarations, and sorts before
relating source truth to truth of the typed assertions. -/
theorem holds_iff (s : Script.Accepted) (m : Model) : s.Holds m ↔ holds s.sentence m :=
  Script.holds_iff s m

end Smt
end Silmaril.ProofFormats.ProblemRepresentation

module

public import Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB.Defs
import Silmaril.Proofs.Cerberus.Bmc.GenericExtraction.ModelUB

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB

open Cat ConcreteRC11 Preexec PreexecCat

/-- A reported race needs two active, displayed, noninitial endpoints and a
model-true relation cell. Unique action IDs make the converse exact. -/
theorem mem_edges_iff {σ : Type} (p : Preexecution σ) (h : idsUnique p)
    (c : Candidate (ids p).length) (display : Bool) (s : Readout (ids p).length) (a b : Vertex p) :
    (actionId p a, actionId p b) ∈ edges p c display s ↔
      (s.guardTrue a = true ∧ (c.event a).form.showInReport display = true ∧ (c.event a).thread ≠ .initial) ∧
      (s.guardTrue b = true ∧ (c.event b).form.showInReport display = true ∧ (c.event b).thread ≠ .initial) ∧
      s.raceTrue a b = true :=
  Proofs.mem_edges_iff p h c display s a b

/-- For a checked candidate and agreeing pre-block readouts, the masked model
race pairs determine both the result classification and the execution's UB
fields. A failed CAT check takes precedence even when the race relation is
nonempty; it produces no execution report. -/
theorem checked_projection {σ : Type} (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) (s : Readout (ids p).length) (r : Report (ids p).length)
    (ha : Agrees s (c.envForRC11 p v display))
    (hr : ConcreteRC11.run p v c display = .ok (.checked r)) :
    let es := edges p c display s
    (Result.checked r).classification =
      (if !r.consistent then .inconsistent else if es.isEmpty then .accepted else .undefined) ∧
    ubView (extract p v c display) =
      (if r.consistent then some ([("race", es)], es.isEmpty) else none) :=
  Proofs.checked_projection p v c display s r ha hr

end Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB

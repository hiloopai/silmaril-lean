module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteRC11

open Preexec PreexecCat Cat

variable {σ : Type}

theorem checkPartition_iff (p : Preexecution σ) (c : Candidate (ids p).length) :
    c.checkPartition p = true ↔ ∀ a : Vertex p,
      (c.event a).thread = .initial ↔ ∃ i ∈ p.initialActions, i.id = actionId p a := by
  simp only [Candidate.checkPartition, List.all_eq_true, mem_vertices, true_implies, beq_iff_eq]
  apply forall_congr'; intro a
  rw [Bool.eq_iff_iff]; simp

theorem env_ext_iff (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length)
    (display : Bool) (a b : Vertex p) :
    (c.envForRC11 p v display).baseRel .ext a b = true ↔ (c.event a).thread ≠ (c.event b).thread := by
  simp [Candidate.envForRC11, Env.baseRel]

/-- Passing the two input checks hands the exact constructed environment to the
pinned evaluator, regardless of which vertices will be visible in observations. -/
theorem run_of_checks (p : Preexecution σ) (v : σ) (c : Candidate (ids p).length) (display : Bool)
    (hp : c.checkPartition p = true) (hw : BaseWitness.checkPreexec p v c.witness = true) :
    run p v c display = Result.checked <$> RC11.program.run (c.envForRC11 p v display) := by
  simp [run, runWith, hp, hw]

end Silmaril.Cerberus.Bmc.ConcreteRC11

module

public import Silmaril.Languages.Python.Symbolic.Response.Thms

/-! Kernel-checked acceptance and negative controls. No native evaluation. -/
@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.Response.Examples
open Core.Closure.Generator Machine.Response Semantics.SOS

def service : Service := fun heap address => heap[address]?
def active : Loop := ⟨0, 0, [.yieldValue (.local 0)], none⟩
def suspended : Memory := ⟨[.int 7], ⟨[none], [], some active, none⟩⟩
def residual : Frame := ⟨[some (.int 7)], [],
  some { active with pending := some active.body }, none⟩
def answer : Candidate := ⟨active, .int 7, residual⟩

theorem accepted : check service suspended answer = true := by decide

theorem response_derives : Derives (rules service)
    (.step suspended (.value (.int 7)) ⟨suspended.heap, residual⟩) :=
  ((valid_iff_derivation service suspended answer).mp (by decide)).1

/-- Service and allocation succeed, but the actual partial slot write fails. -/
def badActive : Loop := { active with target := 4 }
def badSource : Memory := { suspended with frame := { suspended.frame with loop := some badActive } }
def badAnswer : Candidate := ⟨badActive, .int 7, residual⟩

def droppedDefinedness (before : Memory) (candidate : Candidate) : Prop :=
  before.frame.loop = some candidate.active ∧ candidate.active.pending = none ∧
  candidate.active.iterator < before.heap.length ∧
  service before.heap candidate.active.iterator = some candidate.value

theorem dropped_definedness_accepts : droppedDefinedness badSource badAnswer := by unfold droppedDefinedness; decide
theorem definedness_rejects : check service badSource badAnswer = false := by decide

theorem no_bad_certificate : ¬ (Derives (rules service)
    (.step badSource (.value badAnswer.value) ⟨badSource.heap, badAnswer.residual⟩) ∧
    badSource.frame.loop = some badAnswer.active ∧ badAnswer.active.pending = none) :=
  fun h => (by decide : ¬ Valid service badSource badAnswer)
    ((valid_iff_derivation service badSource badAnswer).mpr h)

theorem no_bad_derivation : ¬ Derives (rules service)
    (.step badSource (.value badAnswer.value) ⟨badSource.heap, badAnswer.residual⟩) :=
  fun h => no_bad_certificate ⟨h, by decide, by decide⟩

/-- Repeating another candidate forever does not cover this valid answer. -/
theorem starvation_control (tick : Nat) :
    answer ∉ answers service suspended ((fun _ : Nat => [badAnswer]) tick) := by
  change answer ∉ answers service suspended [badAnswer]
  decide

theorem covered : answer ∈ answers service suspended [badAnswer, answer] := by decide

#print axioms response_derives
#print axioms no_bad_derivation
#print axioms answer_coverage
end Silmaril.Languages.Python.Symbolic.Response.Examples

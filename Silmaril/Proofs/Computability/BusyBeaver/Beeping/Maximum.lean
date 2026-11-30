module

public import Silmaril.Computability.BusyBeaver.Beeping.Defs
import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Beeping.Observation
import Mathlib.Data.Finset.Max

public section

namespace Silmaril.Computability.BusyBeaver.BeepingProofs

variable (Q Γ : Type) [Finite Q] [Finite Γ] [Inhabited Q] [Inhabited Γ] [DecidableEq Q]

theorem mem_beepingScores_iff (t : Nat) :
    t ∈ beepingScores Q Γ ↔ ∃ m : BeepingMachine Q Γ, m.BeepScore t := by
  classical
  simp [beepingScores, BeepingMachine.Proofs.mem_beepScore_iff]

private theorem scores_nonempty : (beepingScores Q Γ).Nonempty := by
  let m : BeepingMachine Q Γ := ⟨⟨fun _ _ => none⟩, default⟩
  have hbeep : m.beepAt 1 = true := by
    simp [m, BeepingMachine.beepAt, BeepingMachine.beepAtFrom, Machine.initial]
  refine ⟨1, (mem_beepingScores_iff Q Γ 1).mpr ⟨m, Or.inl ⟨hbeep, ?_⟩⟩⟩
  intro t ht
  apply BeepingMachine.Proofs.beepAt_false_after_halt m (halt := 1) ?_ ht
  exact (Machine.mem_haltTime_iff _ 1).mpr ⟨Machine.initial, rfl, rfl⟩

theorem maxBeepScore_spec (t : Nat) :
    maxBeepScore Q Γ = t ↔
      (∃ m : BeepingMachine Q Γ, m.BeepScore t) ∧
        ∀ (m : BeepingMachine Q Γ) s, m.BeepScore s → s ≤ t := by
  change (beepingScores Q Γ).sup id = t ↔ _
  constructor
  · rintro rfl
    have hmem := Finset.sup_mem_of_nonempty (f := id) (scores_nonempty Q Γ)
    refine ⟨(mem_beepingScores_iff Q Γ _).mp ?_, fun m s hs => ?_⟩
    · simpa using hmem
    · exact Finset.le_sup (f := id) ((mem_beepingScores_iff Q Γ s).mpr ⟨m, hs⟩)
  · rintro ⟨⟨m, hm⟩, hub⟩
    apply le_antisymm
    · apply Finset.sup_le
      intro s hs
      obtain ⟨witness, hwitness⟩ := (mem_beepingScores_iff Q Γ s).mp hs
      exact hub witness s hwitness
    · exact Finset.le_sup (f := id) ((mem_beepingScores_iff Q Γ t).mpr ⟨m, hm⟩)

end Silmaril.Computability.BusyBeaver.BeepingProofs

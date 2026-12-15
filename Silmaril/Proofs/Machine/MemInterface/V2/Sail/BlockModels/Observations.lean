module

public import Silmaril.Machine.MemInterface.V2.Sail.BlockModels.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BlockModels.Proofs

open Silmaril.X86.MemoryModel.Tso BlockBridge
open RaceLadder (Model Fault)
open RaceUB (Policy)

variable {T : Type} [DecidableEq T] (b : Model) (p : Policy)
  (q : T → Cursor) (m : Mem) (o : Outcome T)

theorem base_iff : o ∈ base b q m ↔ evaluates q o.events o.values ∧ feasible b m o := by
  cases b with
  | sc => exact sc_iff ..
  | tso => exact tso_iff ..
  | ra =>
    change (∃ q', RA.Runs program q q' m o.events o.heap ∧ finished q' o.values) ↔ _
    simp only [RA.runs_iff, ← schedule_iff, @and_right_comm _ _ (finished _ o.values),
      exists_and_right, feasible]

theorem checked_iff : o ∈ checked b p q m ↔ Fault b p program q m ∨
    (RaceUB.clean p [] (o.events.map RaceUB.Action.mem) = true ∧
      evaluates q o.events o.values ∧ feasible b m o) := by
  rw [← base_iff]
  constructor
  · rintro ⟨q', fault | ⟨ok, run⟩, done⟩
    · exact .inl fault
    · exact .inr ⟨ok, q', run, done⟩
  · rintro (fault | ⟨ok, q', run, done⟩)
    · exact ⟨fun t => ⟨.yield 0, fun _ => o.values t⟩, .inl fault, fun _ => rfl⟩
    · exact ⟨q', .inr ⟨ok, run⟩, done⟩

theorem drf (safe : ¬ Fault .sc .conflict program q m) :
    base .ra q m = base .sc q m := by
  ext o
  exact exists_congr fun _ =>
    and_congr_left fun _ => RaceUB.ra_iff_sc_of_no_fault safe

end Silmaril.Machine.MemInterface.V2.Sail.BlockModels.Proofs

module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Safety
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Data
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Steps

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

open SchedulerRA (agrees)
open SSA.RAModelBridge (Faults)

variable {c d : Source X} {B : Finset Nat} {u v : Mem}

private theorem preserve (st : Both root c B d ∨ (B = ∅ ∧ c = d))
    (wf : c.mem.WF) (res : SSA.Nom.supp c.mem.heap ⊆ c.known)
    (sm : SSA.Nom.supp (𝔸 := Nat) d.mem.heap ⊆ SSA.Nom.supp c.mem.heap)
    (dom : d.mem.heap.dom = c.mem.heap.dom)
    (ok : Mapped c.mem.heap es ∨ ¬ Faults root c) :
    d.mem.WF ∧ SSA.Nom.supp d.mem.heap ⊆ d.known ∧ (Mapped d.mem.heap es ∨ ¬ Faults root d) := by
  rcases st with st | ⟨_, rfl⟩
  · refine ⟨SSA.RAModelBridge.run_wf wf (.step st.1 (.refl _)), ?_, ?_⟩
    · rw [st.1.2.2]
      exact fun _ h => Finset.mem_union_left _ (res (sm h))
    · rcases ok with all | safe
      · left; intro e he
        have mapped := all e he
        unfold SchedulerRA.mapped at *
        split at mapped <;> simp_all
      · right
        rintro ⟨_, f, more, bad⟩
        exact safe ⟨_, f, .step st.1 more, bad⟩
  · exact ⟨wf, res, ok⟩

private theorem advance {a : Action Nat} {z : Site X}
    (node : Issue root (site c) a z) (st : Protocol.step u a v)
    (wf : c.mem.WF) (res : SSA.Nom.supp c.mem.heap ⊆ c.known) (eq : agrees u c.mem.heap)
    (ok : Mapped c.mem.heap (a :: es) ∨ ¬ Faults root c) :
    ∃ B d, site d = z ∧ Turn root c a B d ∧ agrees v d.mem.heap ∧ d.mem.WF ∧
      SSA.Nom.supp d.mem.heap ⊆ d.known ∧ (Mapped d.mem.heap es ∨ ¬ Faults root d) := by
  have more : Mapped c.mem.heap es ∨ ¬ Faults root c :=
    ok.imp_left fun all e he => all e (.tail _ he)
  cases a with
  | mem e =>
    cases node with
    | mem issue =>
      have here := ok.elim (fun all => all e (.head _))
        (fun safe => mapped_of_safe issue (fun bad => safe ⟨∅, c, .refl _, bad⟩))
      obtain ⟨d, hd, go, heap, dom, sm⟩ := data_step issue st wf eq here
      exact ⟨_, d, hd, go, heap, preserve (turn_cases go) wf res sm dom more⟩
  | sync t op =>
    obtain ⟨B, d, hd, go, heap⟩ := sync_step node res
    change v = u at st
    subst v
    exact ⟨B, d, hd, go, heap.symm ▸ eq,
      preserve (turn_cases go) wf res (by rw [heap]) (by rw [heap]) more⟩

theorem replay (sched : Scheduled root q es r) (sc : Execution Protocol.step u es v)
    (start : site c = q.1.1) (wf : c.mem.WF) (res : SSA.Nom.supp c.mem.heap ⊆ c.known)
    (eq : agrees u c.mem.heap) (ok : Mapped c.mem.heap es ∨ ¬ Faults root c) :
    ∃ B d, Path root c es B d ∧ site d = r.1.1 ∧ agrees v d.mem.heap := by
  obtain ⟨zs, h, rfl⟩ := sched
  induction h generalizing c u with
  | refl =>
    cases sc
    exact ⟨∅, c, .nil _, start, eq⟩
  | @stepL s z t zs f st _ ih =>
    cases z with
    | env => exact st.1.2.elim
    | silent i =>
      have loc : Local root (site c) i t.1.1 := start.symm ▸ st.1.1.1
      obtain ⟨B, d, hd, both, heap⟩ := silent_step loc res
      obtain ⟨w, reserved, more⟩ := preserve (.inl both) wf res (by rw [heap]) (by rw [heap]) ok
      obtain ⟨D, b, path, out⟩ := ih hd w reserved (heap.symm ▸ eq) sc more
      exact ⟨B ∪ D, b, .localStep (hd.symm ▸ loc) both path, out⟩
    | effect i a =>
      cases sc with
      | cons act tail =>
        obtain ⟨B, d, hd, go, eq', w, reserved, more⟩ :=
          advance (start.symm ▸ (effect st).1) act wf res eq ok
        obtain ⟨D, b, path, out⟩ := ih hd w reserved eq' tail more
        exact ⟨B ∪ D, b, .visible go path, out⟩

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

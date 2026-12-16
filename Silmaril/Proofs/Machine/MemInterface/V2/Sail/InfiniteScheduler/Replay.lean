module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Memories
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Trace

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

open MixedScheduler (site Both Path)
open SSA.RAModelBridge (Faults)
open SchedulerRA (agrees)
variable {c₀ : Source X} {c : Nat → Source X} {B : Nat → Finset Nat}

private def Sound (root : Nat) (k : Nat → Tick) (d : Source X) :=
  d.mem.WF ∧ SSA.Nom.supp d.mem.heap ⊆ d.known ∧ (Mapped d.mem.heap k ∨ ¬ Faults root d)

private theorem preserve {d e : Source X} {D : Finset Nat} (inv : Sound root k d)
    (step : Both root d D e ∨ (D = ∅ ∧ d = e))
    (dom : e.mem.heap.dom = d.mem.heap.dom)
    (sm : SSA.Nom.supp (𝔸 := Nat) e.mem.heap ⊆ SSA.Nom.supp d.mem.heap) : Sound root k e := by
  rcases step with st | ⟨_, rfl⟩
  · refine ⟨SSA.RAModelBridge.run_wf inv.1 (.step st.1 (.refl _)), ?_, ?_⟩
    · rw [st.1.2.2]
      exact fun _ h => Finset.mem_union_left _ (inv.2.1 (sm h))
    · rcases inv.2.2 with all | safe
      · left
        intro n t a ha
        have mapped := all n t a ha
        unfold SchedulerRA.mapped at *
        split at mapped <;> simp_all
      · right
        rintro ⟨_, f, more, bad⟩
        exact safe ⟨_, f, .step st.1 more, bad⟩
  · exact inv

private theorem advance {d : Source X} {n : Nat} (h : Runs .sc root q k m)
    (inv : Sound root k d) (start : site d = (q n).1.1) (eq : agrees (m n) d.mem.heap) :
    ∃ e, (Sound root k e ∧ site e = (q (n + 1)).1.1 ∧ agrees (m (n + 1)) e.mem.heap) ∧
      ∃ D, Link root d (k n) D e := by
  have ctl := h.1 n
  have sc := h.2 n
  cases tick : k n with
  | env => rw [tick] at sc; exact sc.elim
  | silent t =>
    rw [tick] at ctl sc
    have node := ctl.1.1.1
    rw [← start] at node
    obtain ⟨D, e, hd, st, heap⟩ := MixedScheduler.silent_step node inv.2.1
    have next := preserve inv (.inl st) (by rw [heap]) (by rw [heap])
    exact ⟨e, ⟨next, hd, by rw [heap, show m (n + 1) = m n from sc]; exact eq⟩,
      D, hd.symm ▸ node, st⟩
  | effect t a =>
    rw [tick] at ctl sc
    have node := (MixedScheduler.effect ctl).1
    rw [← start] at node
    cases a with
    | sync i op =>
      obtain ⟨D, e, hd, st, heap⟩ := MixedScheduler.sync_step node inv.2.1
      have next := preserve inv (MixedScheduler.turn_cases st) (by rw [heap]) (by rw [heap])
      exact ⟨e, ⟨next, hd, by rw [heap, show m (n + 1) = m n from sc]; exact eq⟩, D, st⟩
    | mem a =>
      generalize he : (q (n + 1)).1.1 = z at node ⊢
      cases node with
      | mem go =>
        have live := inv.2.2.elim (fun all => all n t a tick)
          (fun safe => MixedScheduler.mapped_of_safe go (fun bad => safe ⟨∅, d, .refl _, bad⟩))
        obtain ⟨e, hd, st, heap, dom, sm⟩ := MixedScheduler.data_step go sc inv.1 eq live
        exact ⟨e, ⟨preserve inv (MixedScheduler.turn_cases st) dom sm, hd, heap⟩, ∅, st⟩

theorem replay {b : RaceLadder.Model} (h : Runs b root q k m)
    (start : site c₀ = (q 0).1.1) (eq : agrees (m 0) c₀.mem.heap)
    (wf : c₀.mem.WF) (res : SSA.Nom.supp c₀.mem.heap ⊆ c₀.known)
    (ok : Mapped c₀.mem.heap k ∨ ¬ Faults root c₀) :
    ∃ c B, c 0 = c₀ ∧ Linked root q k m c B := by
  let I n (d : Source X) := Sound root k d ∧ site d = (q n).1.1 ∧ agrees (m n) d.mem.heap
  have init : I 0 c₀ := ⟨⟨wf, res, ok⟩, start, eq⟩
  have grow (n : Nat) (d : Source X) (hd : I n d) :
      ∃ e, I (n + 1) e ∧ ∃ D, Link root d (k n) D e := advance (to_sc h) hd.1 hd.2.1 hd.2.2
  obtain ⟨s, hs, inv, step⟩ := chain init grow
  exact ⟨s, fun n => (step n).choose, hs, fun n => ⟨(inv n).2.1, (inv n).2.2, (step n).choose_spec⟩⟩

private theorem append {xs ys : List (Action Nat)} {a d e : Source X} {U V : Finset Nat}
    (f : Path root a xs U d) (g : Path root d ys V e) : Path root a (xs ++ ys) (U ∪ V) e := by
  induction f with
  | nil => simpa using g
  | localStep l go _ ih => rw [Finset.union_assoc]; exact .localStep l go (ih g)
  | visible st _ ih => rw [Finset.union_assoc]; exact .visible st (ih g)

theorem source_prefix (h : Linked root q k m c B) (n : Nat) :
    Path root (c 0) (visible k n) (names B n) (c n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [names, visible_next]
    apply append ih
    have go := (h n).2.2
    rw [← Finset.union_empty (B n)]
    cases e : k n <;> rw [e] at go
    · exact .localStep go.1 go.2 (.nil _)
    · exact .visible go (.nil _)
    · exact go.elim

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

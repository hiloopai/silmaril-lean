module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Prefixes

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

theorem to_sc {b : RaceLadder.Model} (h : Runs b root q k m) : Runs .sc root q k m := by
  obtain ⟨ctl, exec⟩ := h
  refine ⟨ctl, ?_⟩
  cases b with
  | sc => exact exec
  | ra =>
    obtain ⟨s, start, run, eq⟩ := exec
    apply sc_of_cuts ctl
    intro n
    have pre := memory_prefix run n
    rw [start] at pre
    rw [← eq n]
    exact Protocol.ra_replay pre (MixedScheduler.clean_word (scheduled_prefix ctl n) .conflict)
  | tso =>
    obtain ⟨s, start, run, eq⟩ := exec
    apply sc_of_cuts ctl
    intro n
    have pre := memory_prefix run n
    rw [start] at pre
    rw [← eq n]
    exact MixedScheduler.tso_prefix (scheduled_prefix ctl n) pre

private theorem ordinary {a : Action Nat} {l z : MixedScheduler.Site X}
    (h : MixedScheduler.Issue root l a z) (t x : Nat) (xs ys : List Byte) :
    a ≠ .mem (.rmw t x xs ys) := by
  rintro rfl
  cases h with | mem go => cases go

theorem to_ra (h : Runs .sc root q k m) : Runs .ra root q k m := by
  obtain ⟨inv, start, step⟩ := Protocol.extendible (T := Nat) (m 0)
  let I n (s : Protocol.RAState Nat) := inv s ∧ RA.finalMem s.bytes = m n
  have init : I 0 (Protocol.RAState.embed (RA.initial (m 0))) := ⟨start, rfl⟩
  have grow (n : Nat) (s : Protocol.RAState Nat) (is : I n s) :
      ∃ u, I (n + 1) u ∧ lift Protocol.RAStep s (k n) u := by
    have ctrl := h.1 n
    have sc := h.2 n
    cases e : k n <;> rw [e] at ctrl sc
    · exact ⟨s, ⟨is.1, is.2.trans sc.symm⟩, rfl⟩
    · rw [← is.2] at sc
      obtain ⟨v, st, eq, ok⟩ := step s is.1 _ _ sc (ordinary (MixedScheduler.effect ctrl).1)
      exact ⟨v, ⟨ok, eq⟩, st⟩
    · exact sc.elim
  obtain ⟨s, hs, inv, run⟩ := chain init grow
  exact ⟨h.1, s, hs, run, fun n => (inv n).2⟩

private theorem drained {a : Action Nat} {u v : Mem} (go : Protocol.step u a v) :
    MixedScheduler.buffered (xembed u) a (xembed v) := by
  have one {s t : XState Nat} (h : Execution MixedScheduler.buffered s [a] t) :
      MixedScheduler.buffered s a t := by cases h with | cons st tail => cases tail; exact st
  exact one (MixedScheduler.tso_embed (.cons go (.nil _)))

theorem to_tso (h : Runs .sc root q k m) :
    Follows MixedScheduler.buffered k (fun n => xembed (m n)) := by
  intro n
  have go := h.2 n
  cases e : k n <;> rw [e] at go
  · exact congrArg xembed go
  · exact drained go
  · exact go.elim

theorem runs_iff {b : RaceLadder.Model} : Runs b root q k m ↔ Runs .sc root q k m := by
  refine ⟨to_sc, fun h => ?_⟩
  cases b with
  | sc => exact h
  | ra => exact to_ra h
  | tso =>
    refine ⟨h.1, _, rfl, to_tso h, ?_⟩
    intro n
    funext x
    unfold MixedScheduler.overlay
    split <;> rfl

theorem checked_iff {b : RaceLadder.Model} {p : Policy} :
    Checked b p root q k m ↔ Runs .sc root q k m := by
  refine ⟨fun h => to_sc (h.resolve_left MixedScheduler.race_free).2, fun h => ?_⟩
  exact .inr ⟨fun n => MixedScheduler.clean_word (scheduled_prefix h.1 n) p, runs_iff.mpr h⟩

theorem cuts_iff {b : RaceLadder.Model} {p : Policy} (ctl : ControlPath root q k) :
    Checked b p root q k m ↔ ∀ n, MixedScheduler.Checked b p root (q 0) (q n) (m 0) (visible k n) (m n) := by
  constructor
  · intro h n
    exact MixedScheduler.checked_iff.mpr
      ⟨scheduled_prefix ctl n, memory_prefix (checked_iff.mp h).2 n⟩
  · intro h
    exact checked_iff.mpr ⟨ctl, sc_of_cuts ctl (fun n => (MixedScheduler.checked_iff.mp (h n)).2)⟩

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Control
import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {s v : XState Thread} {q q' : State} {e : XEvent Thread}

/-- Readers have no private writes. Once a reader sees a one, it is
public and stays public. The last reader to finish cannot see a zero
at the address where the other reader already saw a one. -/
private structure Good (q : State) (s : XState Thread) : Prop where
  queued : ∀ t a bs, (a, bs) ∈ s.buffer t → bs = [1] ∧ ∃ i, t = .writer i
  seen : ∀ i, q.regs i = .first 1 ∨ q.regs i = .both 1 0 → s.memory (address i).toNat = some 1
  excludes : (q.regs false, q.regs true) ≠ splitResult

private theorem Good.flush (g : Good q s) (h : XFlush s v) : Good q v := by
  cases h with
  | head t a bs tail oldest =>
    obtain ⟨rfl, _⟩ := g.queued t a bs (by rw [oldest]; simp)
    refine ⟨?_, ?_, g.excludes⟩
    · intro u b cs hm
      apply g.queued u b cs
      by_cases he : u = t
      · subst u
        rw [oldest]
        exact List.mem_cons_of_mem _ (by simpa using hm)
      · simpa [he] using hm
    · intro i hi
      have old := g.seen i hi
      change writeMem s.memory a [1] (address i).toNat = some 1
      by_cases eq : a = (address i).toNat
      · simp [writeMem, entryByte, eq]
      · have outside : ¬ RA.InSpan a 1 (address i).toNat := by unfold RA.InSpan; omega
        rw [writeMem, (RA.entry_none a [1] _).mpr outside, old]; rfl

private theorem Good.flushes (g : Good q s) (hs : XFlushes s v) : Good q v := by
  induction hs with
  | refl => exact g
  | tail _ h ih => exact ih.flush h

private theorem Good.store (g : Good q s) (i : Bool) (a : Nat) :
    Good (q.post i) (enqueue s (.writer i) a [1]) := by
  refine ⟨?_, g.seen, g.excludes⟩
  intro t b bs hm
  by_cases eq : t = .writer i
  · subst t
    simp only [enqueue, Function.update_self, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact g.queued _ _ _ hm
    · exact ⟨(Prod.mk.inj hm).2, i, rfl⟩
  · exact g.queued _ _ _ (by simpa [enqueue, eq] using hm)

private theorem Good.shared (g : Good q s) {i : Bool} {a : Nat} {b : Byte}
    (h : readView s (.reader i) a 1 = some [b]) : s.memory a = some b := by
  have empty : s.buffer (.reader i) = [] := by
    cases he : s.buffer (.reader i) with
    | nil => rfl
    | cons x xs =>
      obtain ⟨_, j, bad⟩ := g.queued (.reader i) x.1 x.2 (by simp [he])
      cases bad
  cases hm : s.memory a <;> simp [readView, readMem, viewMem, empty, readBufByte, hm] at h ⊢
  exact h

private theorem Good.receive (g : Good q s) (i : Bool) (r : Registers)
    (seen : r = .first 1 ∨ r = .both 1 0 → s.memory (address i).toNat = some 1)
    (zero : r = .both 1 0 → s.memory (address (!i)).toNat = some 0) :
    Good (q.receive i r) s := by
  refine ⟨g.queued, ?_, ?_⟩
  · intro j hj
    by_cases eq : j = i
    · subst j; exact seen (by simpa [State.receive] using hj)
    · exact g.seen j (by simpa [State.receive, eq] using hj)
  · intro split
    have all (j : Bool) : (q.receive i r).regs j = .both 1 0 := by
      cases j
      · exact congrArg Prod.fst split
      · exact congrArg Prod.snd split
    have here : r = .both 1 0 := by simpa [State.receive] using all i
    have there : q.regs (!i) = .both 1 0 := by simpa [State.receive] using all (!i)
    have one := g.seen (!i) (.inr there)
    rw [zero here] at one
    cases one

private theorem Good.tick (g : Good q s) (hc : Step address q e q') (hm : XStep s e v) :
    Good q' v := by
  cases hc with
  | store i _ => cases hm; exact g.store i _
  | first i b _ =>
    cases hm with
    | load _ _ _ read =>
      refine g.receive i _ ?_ (by simp)
      intro hb
      have : b = 1 := by simpa using hb
      subst b
      exact g.shared read
  | second i b c prev =>
    cases hm with
    | load _ _ _ read =>
      refine g.receive i _ ?_ ?_
      · intro hb
        have : b = 1 ∧ c = 0 := by simpa using hb
        exact g.seen i (.inl (by rw [prev, this.1]))
      · intro hc
        rw [← (Registers.both.inj hc).2]
        exact g.shared read

private theorem Good.run {es : List (XEvent Thread)} (g : Good q s)
    (hc : Execution (Step address) q es q') (hm : Execution XWeakStep s es v) : Good q' v := by
  induction hc generalizing s with
  | nil => cases hm; exact g
  | cons step _ ih =>
    cases hm with
    | cons h rest =>
      obtain ⟨_, _, before, instruction, after⟩ := h
      exact ih (((g.flushes before).tick step instruction).flushes after) rest

theorem tso_forbidden {es : List (XEvent Thread)}
    (h : Visible.Runs ((program address).run Control.tso XFlush)
      (start, xembed Litmus.zeroMem) es (q, v)) : (q.regs false, q.regs true) ≠ splitResult := by
  obtain ⟨ctrl, hm⟩ := (Visible.tso_execution_iff _ _ _ (xembed _) _ _ (.inr fun _ => rfl)).mp h
  have init : Good start (xembed Litmus.zeroMem) :=
    ⟨by simp [xembed], by simp [start], by decide⟩
  exact (init.run (steps ctrl) hm).excludes

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Proofs

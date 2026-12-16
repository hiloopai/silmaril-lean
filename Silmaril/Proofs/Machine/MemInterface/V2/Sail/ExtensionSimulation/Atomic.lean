module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Defs
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Words

/-!
An atomic update consumes a new clock number before any pending store.
A failed CAS can skip the number. Neither operation drains other threads.
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs

open Silmaril.X86.MemoryModel.Tso RA.Simulation
open Sail.AtomicWord (prior coherent commit miss)
open Sail.Futex (Addr)

variable {T : Type} {s v : XState T} {k : Nat} {b : Buffers T} {r : RA.State T}
    {words : Addr → Prop} {e : Sail.AtomicWord.Event T} {g : RA.View}

private theorem previous (same : v.buffer = s.buffer) (h : Fits (k + 1) b v) : Fits k b s := by
  refine ⟨?_, ⟨?_, h.valid.apart⟩⟩
  · unfold erase
    congr 1
    exact (congrArg XState.buffer h.erased).trans same
  · intro t
    obtain ⟨later, sorted⟩ := h.valid.ordered t
    exact ⟨fun w hw => (Nat.lt_succ_self k).trans (later w hw), sorted⟩

private theorem bound_advance {f g : RA.View} (h : f ≤ g) (a : Nat) (bs : List Byte) (k : Nat) :
    RA.advance f a bs k ≤ RA.advance g a bs k := by
  intro x
  unfold RA.advance
  split
  · exact max_le_max (h x) le_rfl
  · exact h x

-- All reserved words are four-byte aligned, so updating one never
-- splits any other word into differently stamped parts.
private theorem uniform_update (h : Uniform words r) (a : Addr) (n : Nat) (bs : List Byte)
    (len : bs.length = 4) :
    ∀ w, words w → ∀ x, RA.InSpan w.val 4 x →
      RA.advance r.latest a.val bs n x = RA.advance r.latest a.val bs n w.val := by
  intro w hw x hx
  have same : RA.InSpan a.val 4 x ↔ RA.InSpan a.val 4 w.val := by
    have := a.aligned
    have := w.aligned
    unfold RA.InSpan at *
    omega
  simp only [RA.advance, len, same, h w hw x hx]

variable [DecidableEq T]

private theorem commit_match (hm : Match k s.memory b r g) (valid : Valid (k + 1) b)
    (localView : r.view e.thread ≤ g) (pub : prior r e.cmd.addr ≤ g) :
    Match (k + 1) (Sail.AtomicWord.put s.memory e.cmd.addr e.cmd.desired) b
      (commit r e (k + 1))
      (RA.advance g e.cmd.addr.val (Sail.AtomicWord.bytes e.cmd.desired) (k + 1)) := by
  have both : RA.join (r.view e.thread) (prior r e.cmd.addr) ≤ g :=
    fun x => max_le (localView x) (pub x)
  refine install hm valid e.thread _ _ _ rfl rfl rfl ?_ ?_ ?_
  · apply bound_advance
    split <;> assumption
  · simp only [commit, Function.update_self]
    apply bound_advance
    split <;> assumption
  · intro j ne
    simp [commit, ne]

private theorem miss_match (hm : Match k s.memory b r g)
    (seen : ∀ x, RA.InSpan e.cmd.addr.val 4 x → r.latest e.cmd.addr.val = g x) :
    Match (k + 1) s.memory b (miss r e) g := by
  have next : Match k s.memory b (miss r e) g := by
    refine change_view hm rfl rfl rfl ?_
    intro j x
    by_cases eq : j = e.thread
    · subst j
      simp only [miss, Function.update_self, RA.advance, Sail.AtomicWord.bytes_length, RA.join]
      by_cases hx : RA.InSpan e.cmd.addr.val 4 x
      · simp [RA.InSpan, hx.1, hx.2, seen x hx]
      · simp [hx]
    · simp [miss, eq, RA.join]
  exact { next with
    clock := fun x => (next.clock x).trans (Nat.le_succ k)
    future := fun n live later => next.future n live (by omega) }

theorem atomic {t : T} {c : Sail.AtomicWord.Cmd} {old : Sail.Futex.Word}
    (h : Sail.AtomicWord.tso t c old e s v) (reserved : words e.cmd.addr) :
    (bytes words).Transfer s v (Sail.AtomicWord.ra t c old e) := by
  obtain ⟨rfl, empty, upd, same⟩ := Sail.AtomicWord.tso_iff.mp h
  let e : Sail.AtomicWord.Event T := ⟨t, c, old⟩
  change words c.addr at reserved
  refine ⟨?_, fun k => ⟨k + 1, fun b fit => ?_⟩⟩
  · change FiniteBuffers s → FiniteBuffers v
    simp [FiniteBuffers, same]
  have prev := previous same fit
  refine ⟨b, prev, fun r g hm side => ?_⟩
  change Match k s.memory b r g at hm
  obtain ⟨clean, uniform⟩ := side
  have nextClean : Clean words v := by simpa only [Clean, Clear, same] using clean
  have clear := clean _ reserved
  have read : Sail.Futex.readWord (RA.finalMem r) c.addr = some old :=
    (agree_word prev hm clear).trans upd.1
  have eq (x : Nat) (hx : RA.InSpan c.addr.val 4 x) := (clear_byte prev hm (clear x hx)).1
  have base := eq c.addr.val (by unfold RA.InSpan; omega)
  have past : prior r c.addr ≤ g := by rw [prior, base]; exact hm.shared.past _
  have view := empty_thread prev hm empty
  have coh : coherent r t c.addr := fun x hx =>
    ⟨uniform _ reserved x hx, (max_le (view x) (past x)).trans_eq (eq x hx).symm⟩
  by_cases yes : c.succeeds old = true
  · have new : v.memory = Sail.AtomicWord.put s.memory c.addr c.desired := by
      simpa [Sail.AtomicWord.Cmd.next, yes] using upd.2
    have matched := commit_match (e := e) hm fit.valid view past
    have up : Uniform words (commit r e (k + 1)) :=
      uniform_update uniform c.addr _ _ (Sail.AtomicWord.bytes_length _)
    refine ⟨commit r e (k + 1), RA.advance g c.addr.val (Sail.AtomicWord.bytes c.desired) (k + 1), ?_, ⟨nextClean, up⟩, rfl, read, coh, ?_⟩
    · change Match (k + 1) v.memory _ _ _
      rw [new]; exact matched
    · simp only [yes, ite_true]
      exact ⟨k + 1, next_free hm fit.valid, base ▸ Nat.lt_succ_of_le (hm.clock _), rfl⟩
  · have new := upd.mismatch (Bool.eq_false_iff.mpr yes)
    have matched := miss_match (e := e) hm (fun x hx => (uniform _ reserved x hx).symm.trans (eq x hx))
    refine ⟨miss r e, g, ?_, ⟨nextClean, uniform⟩, rfl, read, coh, ?_⟩
    · change Match (k + 1) v.memory _ _ _
      rw [new]; exact matched
    · simp [yes, e]

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Proofs

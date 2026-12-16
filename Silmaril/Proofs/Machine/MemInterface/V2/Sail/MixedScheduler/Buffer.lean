module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Models
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Safety

import Silmaril.X86.MemoryModel.Tso.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

variable {u v : Mem}

-- Generalize the single-mutex FIFO invariant of Sail.Mutex to a routing
-- function with both mutex and thread channels.
private def Exclusive (o : Rights) (s : XState Nat) : Prop :=
  ∀ x i, o x ≠ .thread i → readBufByte x (s.buffer i) = none

private theorem snoc (buf : List (Nat × List Byte)) (x a : Nat) (bs : List Byte) :
    readBufByte x (buf ++ [(a, bs)]) = (entryByte a bs x).or (readBufByte x buf) := by
  induction buf with
  | nil => simp [readBufByte]
  | cons ent _ ih => cases ent; simp [readBufByte, ih, Option.or_assoc]

variable {o n : Rights} {s s' : XState Nat}

private theorem flush (step : XFlush s s') (h : Exclusive o s) :
    overlay o s' = overlay o s ∧ Exclusive o s' := by
  cases step with
  | head t a bs rest oldest =>
    have clear {x} (ne : o x ≠ .thread t) :
        readBufByte x rest = none ∧ entryByte a bs x = none := by
      simpa [oldest, readBufByte] using h x t ne
    constructor
    · funext x
      cases hw : o x with
      | mutex k => simp [overlay, hw, writeMem, (clear (x := x) (by simp [hw])).2]
      | thread i =>
        by_cases hi : i = t
        · subst i
          simp [overlay, hw, viewMem, writeMem, oldest, readBufByte, Option.or_assoc]
        · simp [overlay, hw, viewMem, hi, writeMem, (clear (x := x) (by simp [hw, hi])).2]
    · intro x i ne
      by_cases eq : i = t
      · subst i; simpa using (clear ne).1
      · simpa [eq] using h x i ne

private theorem flushes (steps : XFlushes s s') (h : Exclusive o s) :
    overlay o s' = overlay o s ∧ Exclusive o s' := by
  induction steps with
  | refl => exact ⟨rfl, h⟩
  | tail _ step ih =>
    obtain ⟨eq, next⟩ := flush step ih.2
    exact ⟨eq.trans ih.1, next⟩

private theorem exchange {t : Nat} {op : Sync Nat} (tr : Transfer o (.sync t op) n)
    (empty : ∀ i, (op.edge t).1 = .thread i → s.buffer i = []) (h : Exclusive o s) :
    overlay n s = overlay o s ∧ Exclusive n s := by
  have clear (x) (ne : n x ≠ o x) (i) : readBufByte x (s.buffer i) = none := by
    by_cases eq : o x = .thread i
    · have edge := (tr x).resolve_left (Ne.symm ne)
      simp [empty i (by rw [edge, eq]), readBufByte]
    · exact h x i eq
  constructor
  · funext x
    by_cases eq : n x = o x
    · simp [overlay, eq]
    · unfold overlay
      split <;> split <;> simp [viewMem, clear x eq]
  · intro x i ne
    by_cases eq : n x = o x
    · exact h x i (eq ▸ ne)
    · exact clear x eq i

private theorem put {t a : Nat} {bs : List Byte} (h : Exclusive o s)
    (guard : ∀ x, RA.InSpan a bs.length x → o x = .thread t) :
    overlay o (enqueue s t a bs) = writeMem (overlay o s) a bs ∧ Exclusive o (enqueue s t a bs) := by
  have miss {x} (ne : o x ≠ .thread t) : entryByte a bs x = none :=
    (RA.entry_none ..).mpr (fun hx => ne (guard x hx))
  constructor
  · funext x
    cases hw : o x with
    | mutex k => simp [overlay, hw, enqueue, writeMem, miss (x := x) (by simp [hw])]
    | thread i =>
      by_cases hi : i = t
      · subst i
        simp [overlay, hw, enqueue, viewMem, writeMem, snoc, Option.or_assoc]
      · simp [overlay, hw, enqueue, viewMem, hi, writeMem, miss (x := x) (by simp [hw, hi])]
  · intro x i ne
    by_cases hi : i = t
    · subst i; simp [enqueue, snoc, miss ne, h x t ne]
    · simpa [enqueue, hi] using h x i ne

private theorem data {e : XEvent Nat} {σ τ : SSA.RAModelBridge.Scheduler Nat X}
    (node : SchedulerRA.Issue root σ e τ) (step : XStep s e s')
    (guard : ∀ x, Covers e x → o x = .thread e.thread) (h : Exclusive o s) :
    SCStep (overlay o s) e (overlay o s') ∧ Exclusive o s' := by
  cases node with
  | @read i a b κ here =>
    cases step with
    | load _ _ _ load =>
      refine ⟨.load _ _ _ _ ?_, h⟩
      have own := guard a (by simp [Covers, span])
      simpa [readView, readMem, overlay, own, XEvent.thread] using load
  | write =>
    cases step
    obtain ⟨eq, next⟩ := put h guard
    exact ⟨eq.symm ▸ .store _ _ _ _, next⟩

private theorem buffer_step {a : Action Nat} {z z' : Site X}
    (node : Issue root z a z') (tr : Transfer o a n)
    (st : buffered s a s') (inv : Exclusive o s) :
    Protocol.step (overlay o s) a (overlay n s') ∧ Exclusive n s' := by
  cases a with
  | mem e =>
    cases node with
    | mem go =>
      obtain ⟨rfl, guard⟩ := tr
      obtain ⟨_, _, pre, step, post⟩ := st
      obtain ⟨before, ih⟩ := flushes pre inv
      obtain ⟨access, ih⟩ := data go step guard ih
      obtain ⟨after, ih⟩ := flushes post ih
      rw [after, ← before]
      exact ⟨access, ih⟩
  | sync t op =>
    obtain ⟨_, pre, _, drain, post⟩ := st
    obtain ⟨before, ih⟩ := flushes pre inv
    obtain ⟨mid, ih⟩ := exchange tr drain ih
    obtain ⟨after, ih⟩ := flushes post ih
    exact ⟨after.trans (mid.trans before), ih⟩

private theorem buffer_replay (sched : Scheduled root q es r)
    (exec : Execution buffered s es s') (inv : Exclusive q.1.2 s) :
    Execution Protocol.step (overlay q.1.2 s) es (overlay r.1.2 s') := by
  obtain ⟨zs, h, rfl⟩ := sched
  induction h generalizing s with
  | refl => cases exec; exact .nil _
  | @stepL a z b zs c st _ ih =>
    cases z with
    | env => exact st.1.2.elim
    | silent t =>
      rw [← st.1.1.2] at inv ⊢
      exact ih inv exec
    | effect t e =>
      cases exec with
      | cons act tail =>
        obtain ⟨go, tr⟩ := effect st
        obtain ⟨sc, next⟩ := buffer_step go tr act inv
        exact .cons sc (ih next tail)

private theorem empty_overlay (o : Rights) (u : Mem) : overlay o (xembed u) = u := by
  funext x; unfold overlay; split <;> rfl

theorem tso_prefix (sched : Scheduled root q es r) {s : XState Nat}
    (exec : Execution buffered (xembed u) es s) :
    Execution Protocol.step u es (overlay r.1.2 s) := by
  simpa only [empty_overlay] using (buffer_replay sched exec (fun _ _ _ => rfl))

theorem tso_replay (sched : Scheduled root q es r)
    (exec : Execution buffered (xembed u) es (xembed v)) : Execution Protocol.step u es v := by
  simpa only [empty_overlay] using buffer_replay sched exec (fun _ _ _ => rfl)

theorem tso_embed (exec : Execution Protocol.step u es v) :
    Execution buffered (xembed u) es (xembed v) := by
  induction exec with
  | nil => exact .nil _
  | @cons s t _ e _ go _ ih =>
    refine .cons ?_ ih
    cases e with
    | mem e =>
      have run := of_sc_x (.cons go (.nil t) : Execution SCStep s [e] t)
      cases run with | cons step tail => cases tail; exact step
    | sync =>
      change t = s at go
      subst t
      exact ⟨_, .refl, rfl, fun _ _ => rfl, .refl⟩

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

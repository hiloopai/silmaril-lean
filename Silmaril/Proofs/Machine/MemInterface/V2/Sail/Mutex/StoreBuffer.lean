module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Mutex.Publication
import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} {k x : Nat}

private theorem snoc (buf : List (Nat × List Byte)) (a : Nat) (bs : List Byte) :
    readBufByte x (buf ++ [(a, bs)]) = (entryByte a bs x).or (readBufByte x buf) := by
  induction buf with
  | nil => simp [readBufByte]
  | cons ent _ ih => cases ent; simp [readBufByte, ih, Option.or_assoc]

/-- All buffered writes of this byte are in the current owner's FIFO. -/
private def exclusive (k x : Nat) (s : XState T) (l : Locks T Unit) : Prop :=
  ∀ i, l.owner k ≠ some i → readBufByte x (s.buffer i) = none

variable [DecidableEq T] {s u : XState T} {l l' : Locks T Unit}

private theorem flush (step : XFlush s u) (h : exclusive k x s l) :
    tsoByte k x u l = tsoByte k x s l ∧ exclusive k x u l := by
  cases step with
  | head t a bs rest oldest =>
    have clear (ne : l.owner k ≠ some t) :
        readBufByte x rest = none ∧ entryByte a bs x = none := by
      simpa [oldest, readBufByte] using h t ne
    constructor
    · cases hw : l.owner k with
      | none => simp [tsoByte, hw, writeMem, (clear (by simp [hw])).2]
      | some i =>
        by_cases hi : i = t
        · subst i
          simp [tsoByte, hw, viewMem, writeMem, oldest, readBufByte, Option.or_assoc]
        · simp [tsoByte, hw, viewMem, hi, writeMem, (clear (by simp [hw, hi])).2]
    · intro i ne
      by_cases eq : i = t
      · subst i; simpa using (clear ne).1
      · simpa [eq] using h i ne

private theorem flushes (steps : XFlushes s u) (h : exclusive k x s l) :
    tsoByte k x u l = tsoByte k x s l ∧ exclusive k x u l := by
  induction steps with
  | refl => exact ⟨rfl, h⟩
  | tail _ step ih =>
    obtain ⟨eq, next⟩ := flush step ih.2
    exact ⟨eq.trans ih.1, next⟩

private theorem tso_transfer {e : Event T} (own : Transfer l.owner e l'.owner)
    (vis : tsoSync e.1 e.2 s l.published u l'.published) (h : exclusive k x s l) :
    tsoByte k x u l' = tsoByte k x s l ∧ exclusive k x u l' := by
  obtain ⟨t, op⟩ := e
  obtain ⟨empty, eq⟩ := vis
  subst u
  change s.buffer t = [] at empty
  cases op with
  | lock j =>
    obtain ⟨free, owners⟩ := (lock_iff ..).mp own
    by_cases eq : k = j
    · subst j
      exact ⟨by simp [tsoByte, owners, free, viewMem, empty, readBufByte],
        fun i _ => h i (by simp [free])⟩
    · simpa [tsoByte, exclusive, owners, eq] using h
  | unlock j =>
    obtain ⟨held, owners⟩ := (unlock_iff ..).mp own
    by_cases eq : k = j
    · subst j
      refine ⟨by simp [tsoByte, owners, held, viewMem, empty, readBufByte], fun i _ => ?_⟩
      by_cases hi : t = i
      · subst i; simp [empty, readBufByte]
      · exact h i (by simp [held, hi])
    · simpa [tsoByte, exclusive, owners, eq] using h

private theorem buffered_store {t : T} {a : Nat} {bs : List Byte}
    (h : exclusive k x s l) (guard : RA.InSpan a bs.length x → l.owner k = some t) :
    tsoByte k x (enqueue s t a bs) l = (entryByte a bs x).or (tsoByte k x s l) ∧
      exclusive k x (enqueue s t a bs) l := by
  have miss (ne : l.owner k ≠ some t) : entryByte a bs x = none :=
    (RA.entry_none ..).mpr (fun hx => ne (guard hx))
  constructor
  · cases hw : l.owner k with
    | none => simp [tsoByte, hw, enqueue, miss (by simp [hw])]
    | some i =>
      by_cases hi : i = t
      · subst i
        simp [tsoByte, hw, enqueue, viewMem, snoc, Option.or_assoc]
      · simp [tsoByte, hw, enqueue, viewMem, hi, miss (by simp [hw, hi])]
  · intro i ne
    by_cases hi : i = t
    · subst i; simp [enqueue, snoc, miss ne, h t ne]
    · simpa [enqueue, hi] using h i ne

private theorem tso_access {t : T} {c : V2.X86.x86Interface.Cmd}
    {r : V2.X86.x86Interface.Reply c} {e : XEvent T}
    (hm : Control.tso t c r e s u) (h : exclusive k x s l)
    (guard : RaceUB.Covers e x → l.owner k = some e.thread) :
    ByteStep x (tsoByte k x s l) (.inl e) (tsoByte k x u l) ∧ exclusive k x u l := by
  obtain ⟨before, after, pre, step, post⟩ := machine_effect Control.tso_factors hm
  obtain ⟨beforeEq, beforeInv⟩ := flushes pre h
  have mid : ByteStep x (tsoByte k x before l) (.inl e) (tsoByte k x after l) ∧
      exclusive k x after l := by
    cases step with
    | load i a bs hr =>
      refine ⟨⟨fun hx => ?_, rfl⟩, beforeInv⟩
      simpa [tsoByte, guard hx, XEvent.thread] using entry_of_read hr hx
    | store => exact buffered_store beforeInv guard
    | fence => exact ⟨rfl, beforeInv⟩
    | rmw => cases hm.1
  obtain ⟨afterEq, afterInv⟩ := flushes post mid.2
  exact ⟨by rw [← beforeEq, afterEq]; exact mid.1, afterInv⟩

theorem tso_publication {P : Control.Program interface T Q} {m : Mem} {q q' : Q}
    {u : XState T × Locks T Unit} {es : List (WordEvent T)}
    (run : Visible.Runs (P.run tso.handle tso.base.env) (q, tsoInitial m) es (q', u))
    (guard : Protected k x none es) :
    Execution (ByteStep x) (m x) es (tsoByte k x u.1 u.2) := by
  suffices ∃ v, Execution (ByteStep x) (m x) es v ∧ tsoByte k x u.1 u.2 = v ∧
      exclusive k x u.1 u.2 by
    obtain ⟨_, path, rfl, _⟩ := this
    exact path
  refine track (fun s l v => tsoByte k x s l = v ∧ exclusive k x s l)
    ?_ ?_ ?_ run guard ⟨rfl, fun _ _ => rfl⟩
  · rintro s u l v step ⟨rfl, h⟩
    exact flush step h
  · rintro t c r e s u l v hm ⟨rfl, h⟩ g
    obtain ⟨effect, next⟩ := tso_access hm h g
    exact ⟨_, effect, rfl, next⟩
  · rintro e s u l l' v own vis ⟨rfl, h⟩
    exact tso_transfer own vis h

end Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs

module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Mutex.Publication
import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} {k x : Nat}

/-- The latest stamp is known either to the owner or, between critical
sections, to the mutex. Unrelated bytes have no such bound. -/
private def current (k x : Nat) (s : RA.State T) (l : Locks T Views) : Prop :=
  s.latest x ≤ (l.owner k).elim (l.published k x) (fun t => s.view t x)

variable [DecidableEq T] {s u : RA.State T} {l l' : Locks T Views}

private theorem current_frame {e : XEvent T} (step : RA.Step s e u)
    (eq : u.latest x = s.latest x) (h : current k x s l) : current k x u l := by
  unfold current at *
  rw [eq]
  cases hw : l.owner k <;> simp only [hw, Option.elim] at *
  · exact h
  · exact h.trans (RA.view_mono step ..)

private theorem ra_transfer {e : Event T} (own : Transfer l.owner e l'.owner)
    (vis : raSync e.1 e.2 s l.published u l'.published) (h : current k x s l) :
    RA.finalMem u = RA.finalMem s ∧ current k x u l' := by
  obtain ⟨t, op⟩ := e
  unfold current at *
  cases op <;> simp only [raSync, Op.sync, RaceUB.Sync.edge, RaceUB.Protocol.RAState.transfer,
    RaceUB.Protocol.RAState.view] at vis
  case lock j =>
    obtain ⟨free, owners⟩ := (lock_iff ..).mp own
    obtain ⟨rfl, views⟩ := vis
    refine ⟨rfl, ?_⟩
    by_cases eq : k = j
    · subst j
      simp only [free, Option.elim] at h
      simp only [owners, Function.update_self, Option.elim]
      exact h.trans (Nat.le_max_right ..)
    · rw [owners, Function.update_of_ne eq, views]
      cases hw : l.owner k with
      | none => simpa [hw] using h
      | some i =>
        simp only [hw, Option.elim] at h
        by_cases hi : i = t
        · subst i
          simp only [Option.elim, Function.update_self]
          exact h.trans (Nat.le_max_left ..)
        · simpa [hi] using h
  case unlock j =>
    obtain ⟨held, owners⟩ := (unlock_iff ..).mp own
    obtain ⟨rfl, views⟩ := vis
    refine ⟨rfl, ?_⟩
    by_cases eq : k = j
    · subst j
      simp only [held, Option.elim] at h
      simp only [owners, views, Function.update_self, Option.elim]
      exact h.trans (Nat.le_max_right ..)
    · simpa [owners, views, eq] using h

private theorem ra_access {e : XEvent T} (step : RA.Step s e u) (h : current k x s l)
    (guard : RaceUB.Covers e x → l.owner k = some e.thread) :
    ByteStep x (RA.finalMem s x) (.inl e) (RA.finalMem u x) ∧ current k x u l := by
  cases e with
  | rmw => cases step
  | fence =>
    obtain ⟨stamps, data⟩ := RA.fence_frame step
    exact ⟨congrFun data x, current_frame step (congrFun stamps x) h⟩
  | load t a bs =>
    obtain ⟨stamps, data⟩ := RA.load_frame step
    refine ⟨⟨fun hx => ?_, congrFun data x⟩, current_frame step (congrFun stamps x) h⟩
    obtain ⟨src, _, read, bounds⟩ := RA.load_sources step
    have seen : s.latest x ≤ s.view t x := by simpa [current, guard hx, XEvent.thread] using h
    obtain ⟨lo, hi, _⟩ := bounds x hx
    have stamp := le_antisymm hi (seen.trans lo)
    simpa [RA.atView, RA.finalMem, stamp] using entry_of_read read hx
  | store t a bs =>
    by_cases hx : RA.InSpan a bs.length x
    · have held : l.owner k = some t := guard hx
      have seen : s.latest x ≤ s.view t x := by simpa [current, held] using h
      cases step with
      | store _ _ _ j _ _ later =>
        have bound := (later x hx).le
        have newest := seen.trans bound
        cases hb : entryByte a bs x with
        | none => exact ((RA.entry_none ..).mp hb hx).elim
        | some b =>
          simp [ByteStep, current, held, RA.finalMem, RA.atView, RA.store, RA.advance,
            ite_eq_left hx, newest, bound, hb]
    · obtain ⟨stamps, data⟩ := RA.store_frame step hx
      exact ⟨by simpa [ByteStep, (RA.entry_none ..).mpr hx], current_frame step stamps h⟩

theorem ra_protocol {P : Control.Program interface T Q}
    {a b : Q × (RA.State T × Locks T Views)} {es : List (WordEvent T)}
    (run : Visible.Runs (P.run ra.handle ra.base.env) a es b) :
    Execution RaceUB.Protocol.RAStep (raState a.2)
      (es.map (Sum.elim RaceUB.Action.mem action)) (raState b.2) := by
  obtain ⟨zs, hz, rfl⟩ := run
  induction zs generalizing a with
  | nil => cases hz; exact .nil _
  | cons z zs ih =>
    obtain ⟨d, h, rest⟩ := Cslib.LTS.MTr.cons_iff.mp hz
    have tail := ih rest
    cases z with
    | silent _ => rw [h.2]; exact tail
    | env => exact h.2.1.elim
    | effect t e =>
      refine .cons ?_ tail
      cases e with
      | inl e =>
        obtain ⟨⟨_, _, hm⟩, frame⟩ := mem_effect h
        unfold raState
        rw [← frame]
        exact .mem _ hm.2
      | inr e =>
        obtain ⟨_, bytes, views⟩ := sync_effect h
        unfold raState
        rw [bytes, views]
        exact .sync _ e.1 e.2.sync

theorem ra_publication {P : Control.Program interface T Q} {m : Mem} {q q' : Q}
    {u : RA.State T × Locks T Views} {es : List (WordEvent T)}
    (run : Visible.Runs (P.run ra.handle ra.base.env) (q, raInitial m) es (q', u))
    (guard : Protected k x none es) :
    Execution (ByteStep x) (m x) es (RA.finalMem u.1 x) := by
  suffices ∃ v, Execution (ByteStep x) (m x) es v ∧ RA.finalMem u.1 x = v ∧
      current k x u.1 u.2 by
    obtain ⟨_, path, rfl, _⟩ := this
    exact path
  refine track (fun s l v => RA.finalMem s x = v ∧ current k x s l)
    (fun h => h.elim) ?_ ?_ run guard ⟨rfl, le_rfl⟩
  · rintro t c r e s u l v hm ⟨rfl, h⟩ g
    obtain ⟨effect, next⟩ := ra_access hm.2 h g
    exact ⟨_, effect, rfl, next⟩
  · rintro e s u l l' v own vis ⟨rfl, h⟩
    obtain ⟨frame, next⟩ := ra_transfer own vis h
    exact ⟨congrFun frame x, next⟩

end Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs

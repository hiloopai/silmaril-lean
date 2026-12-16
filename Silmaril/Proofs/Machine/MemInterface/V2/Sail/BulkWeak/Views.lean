module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BulkWeak.Loop

/-! # Current views are stable on the protected addresses -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {T : Type} [DecidableEq T] {R : Region} {t : T} {s u : RA.State T}

private theorem frame {e : XEvent T} (act : RA.Step s e u) (away : Away R e)
    (hs : Seen R t s) : Seen R t u ∧ Agree R (RA.finalMem u) (RA.finalMem s) := by
  have keep : ∀ x, R x → u.latest x = s.latest x ∧ RA.finalMem u x = RA.finalMem s x := by
    intro x hx
    cases e with
    | load => rw [(RA.load_frame act).1, (RA.load_frame act).2]; exact ⟨rfl, rfl⟩
    | fence => rw [(RA.fence_frame act).1, (RA.fence_frame act).2]; exact ⟨rfl, rfl⟩
    | store => exact RA.store_frame act (away x hx)
    | rmw => exact away.elim
  refine ⟨?_, fun x hx => (keep x hx).2⟩
  intro x hx
  rw [(keep x hx).1]
  exact (hs x hx).trans (RA.view_mono act t x)

private theorem laws (R : Region) (t : T) :
    Laws RA.handler RA.noEnv R t (Seen R t) RA.finalMem where
  frame := by
    rintro s u (env | ⟨_, _, _, _, _, away, act⟩) hs
    · exact env.elim
    · exact frame act.2 away hs
  read := by
    intro a b s u ha act hs
    obtain ⟨stamp, mem⟩ := RA.load_frame act.2
    refine ⟨?_, fun x _ => congrFun mem x, single_read (RA.load_latest act.2 ?_)⟩
    · intro x hx
      rw [stamp]
      exact (hs x hx).trans (RA.view_mono act.2 t x)
    · intro x hx
      have : x = a := by simp only [RA.InSpan, List.length_singleton] at hx; omega
      subst x; exact hs a ha
  write := by
    intro a b s u ha act hs
    obtain ⟨mem, current⟩ := RA.store_latest act.2 (by
      intro x hx
      have : x = a := by simp only [RA.InSpan, List.length_singleton] at hx; omega
      subst x; exact hs a ha)
    refine ⟨?_, fun x _ => congrFun mem x⟩
    intro x hx
    by_cases hit : RA.InSpan a [b].length x
    · exact current x hit
    · rw [(RA.store_frame act.2 hit).1]
      exact (hs x hx).trans (RA.view_mono act.2 t x)

theorem ra_returns {c : Bulk.Call} {policy : T → Mem → Bulk.Policy}
    (cover : Covers R c) (seen : Seen R t s)
    (guard : Bulk.Allowed (Bulk.SC.checked (policy t (RA.finalMem s)) (RA.finalMem s)) c)
    (run : RaRun R t c s u) :
    Seen R t u ∧ Returns R policy t c (RA.finalMem s) (RA.finalMem u) := by
  obtain ⟨current, eq⟩ := sound (laws R t) cover run seen
  exact ⟨current, returns guard eq⟩

theorem acquire {k : Nat} {z y : RA.State T × Mutex.Locks T Mutex.Views}
    (lock : Mutex.ra.extra t (.lock k) () (t, .lock k) z y)
    (pub : ∀ x, R x → z.1.latest x ≤ z.2.published k x) :
    Seen R t y.1 := by
  intro x hx
  have eq := lock.2.2.1
  simp only [Mutex.Op.sync, RaceUB.Sync.edge, RaceUB.Protocol.RAState.transfer,
    RaceUB.Protocol.RAState.view] at eq
  rw [eq]
  simp only [Function.update_self, RA.join]
  exact (pub x hx).trans (Nat.le_max_right _ _)

theorem release {k : Nat} {z y : RA.State T × Mutex.Locks T Mutex.Views}
    (unlock : Mutex.ra.extra t (.unlock k) () (t, .unlock k) z y)
    (current : Seen R t z.1) :
    ∀ x, R x → y.1.latest x ≤ y.2.published k x := by
  intro x hx
  obtain ⟨mem, pub⟩ := unlock.2.2
  simp only [Mutex.Op.sync, RaceUB.Sync.edge, RaceUB.Protocol.RAState.transfer,
    RaceUB.Protocol.RAState.view] at mem pub
  rw [mem, pub, Function.update_self]
  exact (current x hx).trans (Nat.le_max_right _ _)

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Proofs

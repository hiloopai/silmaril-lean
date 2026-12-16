module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Payload

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs

open Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (PC Extra)
open FutexDRF.Proofs (Own preserve change Change futex_same)
open ExtensionRace (run)
open Control (Tick)

variable {T Q : Type} [DecidableEq T] {a : Futex.Addr} {pc : Q → PC}
    {P : Control.Program AtomicWord.WithFutex.interface T Q}

abbrev State (T Q : Type) := (T → Q) × (Mem × Futex.Slots T)

@[expose] def project (a : Futex.Addr) (x : State T Q) (w : Mutex.Owners T) :
    (T → Q) × (Mem × Mutex.Locks T Unit) := (x.1, payload a x.2.1, ⟨w, ()⟩)

@[expose] def tick : Tick T (XEvent T ⊕ Extra T) → Tick T (Mutex.WordEvent T)
  | .env => .env
  | .silent t => .silent t
  | .effect t e => (emit e).elim (.silent t) (.effect t)

abbrev Owns (a : Futex.Addr) (pc : Q → PC) (x : State T Q) (w : Mutex.Owners T) :=
  Own pc x.1 (Futex.readWord x.2.1 a) (w a.val)

abbrev target (a : Futex.Addr) (pc : Q → PC) (P : Control.Program AtomicWord.WithFutex.interface T Q) :=
  run (ExtensionRace.Mutex.profile T .sc) (mutexClient a pc P).interleave

variable {x y : State T Q} {w : Mutex.Owners T} {t : T}

/-- The same transfer justifying the concrete HB edge is legal for
the owner-checked abstract handler. A non-owning acquire is hidden. -/
private theorem transfer {o o' : Option T} {op edge} (mv : Change a.val t o op edge o')
    (owner : w a.val = o) (before : pc (x.1 t) = .held ↔ o = some t)
    (after : pc (y.1 t) = .held ↔ o' = some t)
    (offer : ∃ c r, P.issue (x.1 t) t (.inr c) r (y.1 t)) (others : ∀ s, s ≠ t → y.1 s = x.1 s)
    (keep : payload a y.2.1 = payload a x.2.1) :
    ∃ v : Mutex.Owners T, v a.val = o' ∧ (target a pc P).Tr (project a x w)
      ((op.map (fun cmd => Sum.inr (t, cmd))).elim (.silent t) (.effect t)) (project a y v) := by
  cases mv with
  | stay =>
    refine ⟨w, owner, ⟨⟨.inr ⟨after.trans before.symm, offer⟩, others⟩, ?_⟩, trivial⟩
    simp only [project, keep]
    rfl
  | take =>
    refine ⟨Function.update w a.val (some t), by simp, ?_, trivial⟩
    refine ⟨.inr (.lock a.val), (), ⟨⟨⟨rfl, ?_, after.mpr rfl⟩, offer⟩, others⟩,
      rfl, (Mutex.lock_iff ..).mpr ⟨owner, rfl⟩, keep⟩
    simpa [project] using before
  | drop =>
    refine ⟨Function.update w a.val none, by simp, ?_, trivial⟩
    refine ⟨.inr (.unlock a.val), (), ⟨⟨⟨rfl, before.mpr rfl, ?_⟩, offer⟩, others⟩,
      rfl, (Mutex.unlock_iff ..).mpr ⟨owner, rfl⟩, keep⟩
    simpa [project] using after

theorem step (ok : Discipline a pc P) {z} (inv : Owns a pc x w)
    (hz : (run (ExtensionRace.WithFutex.profile T .sc) P.interleave).Tr x z y) :
    ∃ v, Owns a pc y v ∧ (target a pc P).Tr (project a x w) (tick z) (project a y v) := by
  cases z with
  | env => exact hz.1.2.1.elim
  | silent t =>
    obtain ⟨⟨move, others⟩, same⟩ := hz.1
    refine ⟨w, preserve inv others (ok.silent move) (by rw [← same]; exact inv.free),
      ⟨⟨.inl move, others⟩, ?_⟩, trivial⟩
    simp only [project, same]
    rfl
  | effect t e =>
    obtain ⟨c, r, ⟨offer, others⟩, ans⟩ := hz.1
    rcases c with c | c <;> rcases e with e | e
    · obtain ⟨src, dst, sep⟩ := ok.plain offer ans.2.1.1
      have free := FutexDRF.Proofs.word_frame ans.2.1 sep
      exact ⟨w, preserve inv others (iff_of_true dst src) (free ▸ inv.free),
        ⟨.inl c, r, ⟨offer, others⟩, payload_sc ans.2.1 sep, rfl⟩, trivial⟩
    · exact ans.elim
    · exact ans.elim
    · have call := ok.extra offer
      rcases c with c | c <;> rcases e with e | e
      · obtain ⟨rfl, upd⟩ := AtomicWord.sc_iff.mp ans.2.1
        obtain ⟨o, next, mv⟩ := change inv others call upd
        obtain ⟨v, hv, ht⟩ := transfer (P := P) mv rfl (inv.held t) (next.held t)
          ⟨.inl c, r, offer⟩ others (payload_update call upd)
        exact ⟨v, by unfold Owns; rw [hv]; exact next, ht⟩
      · exact ans.elim
      · exact ans.elim
      · have eq : y.2.1 = x.2.1 := ans.2.2
        have same := futex_same call
        refine ⟨w, preserve inv others same (by rw [eq]; exact inv.free),
          ⟨⟨.inr ⟨same, .inr c, r, offer⟩, others⟩, ?_⟩, trivial⟩
        simp only [project, eq]
        rfl

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection.Proofs

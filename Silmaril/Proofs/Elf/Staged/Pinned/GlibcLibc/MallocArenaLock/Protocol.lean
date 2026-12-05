module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.Defs

public section

namespace Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock
open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol
open Silmaril.Process.Mt (upd)

theorem represents_unlocked {lock : Lock} (h : Represents .unlocked lock) : lock = .free := by
  cases lock <;> simp_all [Represents]

theorem represents_busy {w : LockWord} {lock : Lock} (busy : w ≠ .unlocked)
    (h : Represents w lock) : ∃ owner, lock = .held owner := by
  cases w <;> cases lock <;> simp_all [Represents]

/-- A step that keeps the word and the set of `held` threads keeps the invariant. -/
theorem inv_of_same {s s' : St} (word : s'.word = s.word)
    (held : ∀ u, s'.phase u = .held ↔ s.phase u = .held) (inv : Inv s) : Inv s' := by
  obtain ⟨lock, rep, own⟩ := inv
  exact ⟨lock, word ▸ rep, fun u => (held u).trans (own u)⟩

theorem upd_held {phase : Nat → Phase} {t : Nat} {p : Phase} (old : phase t ≠ .held)
    (new : p ≠ .held) (u : Nat) : upd phase t p u = .held ↔ phase u = .held := by
  unfold upd
  split
  · next same => subst same; simp [old, new]
  · rfl

/-- A thread moving between two phases other than `held`. -/
theorem keep_inv {s : St} {t : Nat} {p : Phase} (old : s.phase t ≠ .held) (new : p ≠ .held)
    (inv : Inv s) : Inv ⟨s.word, upd s.phase t p⟩ :=
  inv_of_same (s := s) rfl (upd_held old new) inv

theorem step_inv {s s' : St} (step : Step s s') (inv : Inv s) : Inv s' := by
  cases step with
  | begin h => exact keep_inv (by simp [h]) (by decide) inv
  | @fastAcquire t h free =>
    obtain ⟨lock, rep, own⟩ := inv
    rw [free] at rep
    have nobody := represents_unlocked rep
    refine ⟨.held t, trivial, fun u => ?_⟩
    show upd s.phase t .held u = .held ↔ _
    unfold upd
    split
    · next same => simp [same]
    · next other =>
      rw [own u, nobody]
      simp only [reduceCtorEq, false_iff, Lock.held.injEq]
      exact Ne.symm other
  | fastFail h busy => exact keep_inv (by simp [h]) (by decide) inv
  | @exchange t h =>
    obtain ⟨lock, rep, own⟩ := inv
    by_cases free : s.word = .unlocked
    · rw [free] at rep
      have nobody := represents_unlocked rep
      refine ⟨.held t, trivial, fun u => ?_⟩
      show upd s.phase t (if s.word = .unlocked then .held else .waiting) u = .held ↔ _
      simp only [free, ite_true]
      unfold upd
      split
      · next same => simp [same]
      · next other =>
        rw [own u, nobody]
        simp only [reduceCtorEq, false_iff, Lock.held.injEq]
        exact Ne.symm other
    · obtain ⟨owner, rfl⟩ := represents_busy free rep
      refine ⟨.held owner, trivial, fun u => ?_⟩
      simp only [free, ite_false]
      rw [upd_held (by simp [h]) (by decide) u]
      exact own u
  | peek h => exact keep_inv (by simp [h]) (by decide) inv
  | block h two => exact keep_inv (by simp [h]) (by decide) inv
  | again h other => exact keep_inv (by simp [h]) (by decide) inv
  | resume h => exact keep_inv (by simp [h]) (by decide) inv
  | @release t h =>
    obtain ⟨lock, _, own⟩ := inv
    have owner : lock = .held t := (own t).1 h
    refine ⟨.free, trivial, fun u => ?_⟩
    show upd s.phase t _ u = .held ↔ _
    unfold upd
    split
    · next same => split <;> simp
    · next other =>
      rw [own u, owner]
      simp only [Lock.held.injEq, reduceCtorEq, iff_false]
      exact Ne.symm other
  | @wake t ws h _ _ blocked =>
    refine inv_of_same (s := s) rfl (fun u => ?_) inv
    show wakePhases (upd s.phase t .out) ws u = .held ↔ s.phase u = .held
    unfold wakePhases
    split
    · next mem => simp [blocked u mem]
    · exact upd_held (by simp [h]) (by decide) u

theorem reach_inv {s s' : St} (run : Reach s s') (inv : Inv s) : Inv s' := by
  induction run with
  | refl => exact inv
  | tail _ step ih => exact step_inv step ih

theorem init_inv {s : St} (init : Init s) : Inv s := by
  refine ⟨.free, by rw [init.1]; trivial, fun t => ?_⟩
  simp [init.2 t]

theorem start_init : Init start := ⟨rfl, fun _ => by simp [start]⟩

theorem mutual_exclusion {s : St} (inv : Inv s) {t u : Nat} (ht : s.phase t = .held)
    (hu : s.phase u = .held) : t = u := by
  obtain ⟨lock, _, own⟩ := inv
  have := ((own t).1 ht).symm.trans ((own u).1 hu)
  simpa using this

theorem unlocked_iff {s : St} (inv : Inv s) : s.word = .unlocked ↔ ∀ t, s.phase t ≠ .held := by
  obtain ⟨lock, rep, own⟩ := inv
  constructor
  · intro free t held
    rw [free] at rep
    have := (own t).1 held
    rw [represents_unlocked rep] at this
    cases this
  · intro nobody
    by_contra busy
    obtain ⟨owner, rfl⟩ := represents_busy busy rep
    exact nobody owner ((own owner).2 rfl)

theorem busy_owner {s : St} (inv : Inv s) (busy : s.word ≠ .unlocked) :
    ∃ t, s.phase t = .held ∧ ∀ u, s.phase u = .held → u = t := by
  obtain ⟨lock, rep, own⟩ := inv
  obtain ⟨owner, rfl⟩ := represents_busy busy rep
  refine ⟨owner, (own owner).2 rfl, fun u hu => ?_⟩
  have := (own u).1 hu
  simp only [Lock.held.injEq] at this
  exact this.symm

/-! ## Interleavings -/

/-- Thread 1 takes the lock on the fast path; thread 2 fails the fast path,
exchanges 2 and blocks; thread 1 releases (reading 2) and its wake names
thread 2; thread 2 resumes, exchanges again and now reads 0. -/
theorem handoff : ∃ blocked s, Reach start blocked ∧ Reach blocked s ∧
    blocked.phase 1 = .held ∧ blocked.phase 2 = .blocked ∧ blocked.word = .contended ∧
    s.phase 2 = .held ∧ s.phase 1 = .out ∧ s.word = .contended := by
  refine ⟨?b, ?s, ?first, ?second, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case first =>
    refine .head (Step.begin (t := 1) rfl) ?_
    refine .head (Step.fastAcquire (t := 1) rfl rfl) ?_
    refine .head (Step.begin (t := 2) rfl) ?_
    refine .head (Step.fastFail (t := 2) rfl (by decide)) ?_
    refine .head (Step.exchange (t := 2) rfl) ?_
    refine .head (Step.block (t := 2) rfl rfl) ?_
    exact .refl
  case second =>
    refine .head (Step.release (t := 1) rfl) ?_
    refine .head (Step.wake (t := 1) (ws := [2]) rfl (by simp) (by simp) (by simp; rfl)) ?_
    refine .head (Step.exchange (t := 2) rfl) ?_
    exact .refl
  all_goals rfl

/-- `FUTEX_WAKE` may wake nobody: thread 2 stays blocked on a free lock with
no thread left to wake it. The protocol (like the process model) does not
exclude a lost wake-up; mutual exclusion still holds. A third thread may then
barge in on the fast path, and thread 2, resuming spuriously, finds it held. -/
theorem wake_nobody : ∃ s s', Reach start s ∧ Reach s s' ∧ s.word = .unlocked ∧
    s.phase 2 = .blocked ∧ (∀ t, s.phase t ≠ .waking) ∧ (∀ t, s.phase t ≠ .held) ∧
    s'.phase 3 = .held ∧ s'.phase 2 = .waiting := by
  refine ⟨?s, ?s', ?first, ?second, ?_, ?_, ?noWaker, ?noHolder, ?_, ?_⟩
  case first =>
    refine .head (Step.begin (t := 1) rfl) ?_
    refine .head (Step.fastAcquire (t := 1) rfl rfl) ?_
    refine .head (Step.begin (t := 2) rfl) ?_
    refine .head (Step.fastFail (t := 2) rfl (by decide)) ?_
    refine .head (Step.exchange (t := 2) rfl) ?_
    refine .head (Step.block (t := 2) rfl rfl) ?_
    refine .head (Step.release (t := 1) rfl) ?_
    refine .head (Step.wake (t := 1) (ws := []) rfl (by simp) (by simp) (by simp)) ?_
    exact .refl
  case second =>
    refine .head (Step.begin (t := 3) rfl) ?_
    refine .head (Step.fastAcquire (t := 3) rfl rfl) ?_
    refine .head (Step.resume (t := 2) rfl) ?_
    refine .head (Step.exchange (t := 2) rfl) ?_
    exact .refl
  case noWaker =>
    intro t
    simp only [wakePhases, upd, start, List.not_mem_nil, ite_false]
    split_ifs <;> decide
  case noHolder =>
    intro t
    simp only [wakePhases, upd, start, List.not_mem_nil, ite_false]
    split_ifs <;> decide
  all_goals rfl

end Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol

module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Race.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (PC Call Extra)
open Futex (Addr Word readWord)
open ExtensionRace.WithFutex (Separated profile)

variable {T Q : Type} {a : Addr} {pc : Q → PC} {P : Control.Program AtomicWord.WithFutex.interface T Q}

theorem separated (h : Discipline a pc P) : Separated (· = a) P.interleave := by
  apply ExtensionRace.Reservation.interleave
  constructor
  · intro q t c r u e issue obs x hx k eq
    subst k
    exact (h.plain issue obs).2.2 x hx
  · intro q t c r u issue
    have call := h.extra issue
    generalize pc q = i, pc u = j at call
    cases call <;> first | rfl | trivial

theorem issuer {t : T} {c r e} (h : Control.Observes t c r e) : e.thread = t := by
  cases h <;> rfl

theorem sc_step {t : T} {c r e m u} (h : Control.sc t c r e m u) : SCStep m e u := by
  let P : Control.Program x86Interface T Unit := ⟨fun _ _ _ => False, fun _ _ _ _ _ => True⟩
  exact ((Control.sc_factors P ((), m) (.effect t e) ((), u)).mp ⟨c, r, trivial, h⟩).2.2

theorem word_frame {t : T} {c r e m u} (h : Control.sc t c r e m u)
    (sep : ∀ x, RaceUB.Covers e x → ¬ RA.InSpan a.val 4 x) : readWord u a = readWord m a := by
  cases sc_step h with
  | load | fence => rfl
  | rmw => cases h.1
  | store _ b bs =>
    have eq (x : Nat) (hx : RA.InSpan a.val 4 x) : writeMem m b bs x = m x := by
      rw [writeMem, (RA.entry_none b bs x).mpr (fun hb => sep x hb hx)]
      rfl
    unfold readWord
    rw [eq a.val, eq (a.val + 1), eq (a.val + 2), eq (a.val + 3)] <;> unfold RA.InSpan <;> omega

/-- When the word is zero there cannot be an owner. The converse
would unnecessarily require the initial word to be present and free. -/
structure Own (pc : Q → PC) (q : T → Q) (w : Option Word) (o : Option T) : Prop where
  held : ∀ t, pc (q t) = .held ↔ o = some t
  free : w = some 0 → o = none

variable {q q' : T → Q} {t : T} {o : Option T} {w v : Option Word}

theorem initial (start : Unheld pc q) : Own pc q w none :=
  ⟨fun t => ⟨fun h => (start t h).elim, fun h => nomatch h⟩, fun _ => rfl⟩

variable [DecidableEq T]

theorem preserve (inv : Own pc q w o) (others : ∀ u, u ≠ t → q' u = q u)
    (same : pc (q' t) = .held ↔ pc (q t) = .held) (free : v = some 0 → o = none) :
    Own pc q' v o := by
  refine ⟨fun u => ?_, free⟩
  by_cases eq : u = t
  · subst u; exact same.trans (inv.held t)
  · rw [others u eq, inv.held]

/-- A stuttering ownership step may still advance the race monitor. -/
inductive Change (k : Nat) (t : T) :
    Option T → Option Mutex.Op → Option (T × RaceUB.Sync T) → Option T → Prop where
  | stay (o edge) : Change k t o none edge o
  | take : Change k t none (some (.lock k)) (some (t, .acquire k)) (some t)
  | drop : Change k t (some t) (some (.unlock k)) (some (t, .release k)) none

private inductive Move (k : Nat) (t : T) (i j : PC) (x y : Option Word) :
    Option Mutex.Op → Option (T × RaceUB.Sync T) → Prop where
  | stay (edge) (same : j = .held ↔ i = .held) (busy : y ≠ some 0) : Move k t i j x y none edge
  | take (free : x = some 0) (busy : y ≠ some 0) (held : j = .held) :
      Move k t i j x y (some (.lock k)) (some (t, .acquire k))
  | drop (held : i = .held) (after : j ≠ .held) :
      Move k t i j x y (some (.unlock k)) (some (t, .release k))

omit [DecidableEq T] in
private theorem moves {i j : PC} {c : AtomicWord.Cmd} {old : Word} {m u : Mem}
    (call : Call a i (.inr (.inl c)) old j) (upd : AtomicWord.Update m c old u) :
    Move a.val t i j (readWord m a) (readWord u a)
      (linearize c old) (ExtensionRace.AtomicWord.sync ⟨t, c, old⟩) := by
  have before := upd.1
  have after := upd.after
  cases call with
  | unlock => exact .drop rfl (by split <;> simp)
  | fast | slow =>
    simp only [AtomicWord.fast, AtomicWord.contend] at before after
    rw [before, after]
    by_cases zero : old = 0#32
    · subst old; exact .take rfl (by simp [AtomicWord.Cmd.next, AtomicWord.Cmd.succeeds]) rfl
    · simp [linearize, AtomicWord.fast, AtomicWord.contend, AtomicWord.Cmd.next,
        AtomicWord.Cmd.acquires, AtomicWord.Cmd.succeeds, AtomicWord.Cmd.releases, zero]
      exact .stay _ (by simp) (by simp [zero])

theorem change {c : AtomicWord.Cmd} {old : Word} {m u : Mem}
    (inv : Own pc q (readWord m a) o) (others : ∀ s, s ≠ t → q' s = q s)
    (call : Call a (pc (q t)) (.inr (.inl c)) old (pc (q' t))) (upd : AtomicWord.Update m c old u) :
    ∃ o', Own pc q' (readWord u a) o' ∧
      Change a.val t o (linearize c old) (ExtensionRace.AtomicWord.sync ⟨t, c, old⟩) o' := by
  have mv := moves (t := t) call upd
  generalize linearize c old = op, ExtensionRace.AtomicWord.sync ⟨t, c, old⟩ = edge at mv ⊢
  cases mv with
  | stay e same busy => exact ⟨o, preserve inv others same (fun h => (busy h).elim), .stay ..⟩
  | take free busy held =>
    have h := inv.free free
    subst o
    refine ⟨some t, ⟨fun s => ?_, fun h => (busy h).elim⟩, .take⟩
    by_cases eq : s = t
    · simp [eq, held]
    · simp [others s eq, inv.held, Ne.symm eq]
  | drop held after =>
    have h := (inv.held t).mp held
    subst o
    refine ⟨none, ⟨fun s => ?_, fun _ => rfl⟩, .drop⟩
    by_cases eq : s = t
    · simp [eq, after]
    · simp [others s eq, inv.held, Ne.symm eq]

theorem futex_same {i j : PC} {c : Futex.Cmd} {r : Futex.Reply c}
    (call : Call a i (.inr (.inr c)) r j) : j = .held ↔ i = .held := by
  cases call <;> simp

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Proofs

module

public import Silmaril.Dwarf.Frame.Range.Defs
import Silmaril.Dwarf.Frame.Call.Thms
import Silmaril.Dwarf.Frame.Eh.Thms

public section
namespace Silmaril.Proofs.Dwarf.Frame.Range

open Silmaril.Dwarf.Frame Silmaril.Dwarf.Frame.Range

private theorem bytes_iff (s : DebugFrame) (linked : s.Linked) (site : CallSite)
    (m : Machine) (eval : Evaluator) (lo n : Nat) :
    checkBytes s site m eval lo n = .ok () ↔
      ∀ pc, lo ≤ pc → pc < lo + n → s.CorrectCall site pc m eval := by
  induction n generalizing lo with
  | zero => simp [checkBytes]; omega
  | succ n ih =>
    rw [checkBytes]
    cases h : s.checkCall site lo m eval with
    | error e =>
      constructor
      · intro h; contradiction
      · intro all
        have := (s.checkCall_iff linked ..).mpr (all lo (by omega) (by omega))
        rw [h] at this
        contradiction
    | ok u =>
      cases u
      simp only [ih]
      constructor
      · intro rest pc lower upper
        by_cases eq : pc = lo
        · subst pc; exact (s.checkCall_iff linked ..).mp h
        · exact rest pc (by omega) (by omega)
      · intro all pc lower upper
        exact all pc (by omega) (by omega)

private theorem units (a b : Except RangeError Unit) :
    a.bind (fun _ => b) = .ok () ↔ a = .ok () ∧ b = .ok () := by
  cases a <;> simp [Except.bind]

private theorem intervals_iff (s : DebugFrame) (linked : s.Linked) (site : CallSite)
    (eval : Evaluator) (stop lo : Nat) (states : List Interval) :
    checkIntervals s site stop eval lo states = .ok () ↔ Covers s site eval stop lo states := by
  induction states generalizing lo with
  | nil =>
    constructor
    · intro h
      rw [checkIntervals] at h
      split at h
      · subst lo; exact .done
      · contradiction
    · intro h; cases h; simp [checkIntervals]
  | cons i rest ih =>
    rw [checkIntervals]
    constructor
    · intro h
      split at h
      · contradiction
      · rename_i eq
        have : lo = i.lo := by omega
        subst lo
        split at h
        · contradiction
        · split at h
          · contradiction
          · rw [units, bytes_iff s linked, ih] at h
            exact .next (by omega) (by omega) (fun pc hl hu => h.1 pc hl (by omega)) h.2
    · intro h
      cases h with
      | next pos limit ok tail =>
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          units, bytes_iff s linked, ih]
        exact ⟨fun pc hl hu => ok pc hl (by omega), tail⟩

theorem range_iff (s : DebugFrame) (linked : s.Linked) (site : CallSite)
    (stop : Nat) (states : List Interval) (eval : Evaluator) :
    s.checkRange site stop states eval = .ok () ↔ s.CorrectRange site stop states eval := by
  unfold DebugFrame.checkRange DebugFrame.CorrectRange
  cases s.covering site.target with
  | nil => simp
  | cons d ds =>
    cases ds with
    | cons _ _ => simp
    | nil =>
      by_cases ok : d.fde.start = site.target ∧ site.target < stop ∧ d.fde.stop = stop
      · simp [ok, intervals_iff s linked]
      · simp [ok]

theorem at_pc {s : DebugFrame} {site : CallSite} {eval : Evaluator} {stop lo pc : Nat}
    {states : List Interval} (h : Covers s site eval stop lo states) (hl : lo ≤ pc) (hu : pc < stop) :
    ∃ i ∈ states, i.lo ≤ pc ∧ pc < i.hi ∧ s.CorrectCall site pc i.machine eval := by
  induction h with
  | done => omega
  | @next i rest _ _ ok _ ih =>
    by_cases lt : pc < i.hi
    · exact ⟨i, by simp, hl, lt, ok pc hl lt⟩
    · obtain ⟨j, hj, good⟩ := ih (by omega)
      exact ⟨j, by simp [hj], good⟩

theorem validate {src : Eh.Source} {site : CallSite} {stop : Nat} {states : List Interval}
    (h : Eh.validateRange src site stop states = .ok (.ok ())) :
    ∃ s, src.Describes s ∧ s.CorrectRange site stop states (scalarEvaluator .little) := by
  unfold Eh.validateRange at h
  cases hs : Eh.decode src with
  | error e => simp [hs, Except.map] at h
  | ok s =>
    have desc := Silmaril.Dwarf.Frame.Eh.decode_sound hs
    exact ⟨s, desc, (range_iff s desc.2.1 ..).mp (by simpa [hs, Except.map] using h)⟩

end Silmaril.Proofs.Dwarf.Frame.Range

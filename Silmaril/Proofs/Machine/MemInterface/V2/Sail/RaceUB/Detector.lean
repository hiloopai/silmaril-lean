module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {T : Type}

theorem conflicts_iff (p : Policy) (e f : XEvent T) :
    conflicts p e f = true ↔
      p.matches e f = true ∧ ∃ x, Covers e x ∧ Covers f x := by
  simp only [conflicts, Bool.and_eq_true, decide_eq_true_eq, Covers]
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, max (span e).1 (span f).1, by omega, by omega⟩
  · rintro ⟨hm, x, h, h'⟩
    exact ⟨hm, by omega⟩

theorem hb_same_thread {e f : XEvent T} (as : List (Action T)) (h : e.thread = f.thread) :
    HB e as f := by
  unfold HB
  rw [h]
  induction as with
  | nil => exact .nil _
  | cons a as ih => exact .cons (.inl rfl) ih

theorem hb_mem (e f : XEvent T) (es : List (XEvent T)) :
    HB e (es.map Action.mem) f ↔ e.thread = f.thread := by
  unfold HB
  induction es with
  | nil =>
    constructor
    · intro h; generalize e.thread = t, f.thread = u at h ⊢; cases h; rfl
    · intro h; rw [h]; exact .nil _
  | cons a es ih =>
    constructor
    · intro h; cases h with
      | cons step rest =>
        rcases step with rfl | ⟨_, _, h, _⟩
        · exact ih.mp rest
        · cases h
    · intro h; exact .cons (.inl rfl) (ih.mpr h)

variable [DecidableEq T]

private theorem advance_seen (m : Mark T) (a : Action T) (c : Channel T) :
    (m.advance a).seen c = true ↔ ∃ d, m.seen d = true ∧ Pass d a c := by
  cases a with
  | mem e => simp [Mark.advance, Pass]
  | sync t op =>
    simp only [Mark.advance, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact ⟨c, h, .inl rfl⟩
      · exact ⟨_, h, .inr ⟨t, op, rfl, rfl⟩⟩
    · rintro ⟨d, h, rfl | ⟨_, _, eq, he⟩⟩
      · exact .inl h
      · cases eq; simp [he, h]

private theorem seen_path (m : Mark T) (as : List (Action T)) (c : Channel T) :
    (as.foldl Mark.advance m).seen c = true ↔
      ∃ d, m.seen d = true ∧ Execution Pass d as c := by
  induction as generalizing m with
  | nil =>
    exact ⟨fun h => ⟨c, h, .nil _⟩, fun ⟨_, h, path⟩ => by cases path; exact h⟩
  | cons a as ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨d, h, path⟩
      obtain ⟨b, seen, step⟩ := (advance_seen ..).mp h
      exact ⟨b, seen, .cons step path⟩
    · rintro ⟨b, seen, path⟩
      cases path with
      | cons step rest => exact ⟨_, (advance_seen ..).mpr ⟨b, seen, step⟩, rest⟩

private theorem seen_hb (e f : XEvent T) (as : List (Action T)) :
    (as.foldl Mark.advance (Mark.start e)).seen (.thread f.thread) = true ↔ HB e as f := by
  rw [seen_path]
  simp [Mark.start, HB]

private theorem event_unchanged (m : Mark T) (as : List (Action T)) :
    (as.foldl Mark.advance m).event = m.event := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih => rw [List.foldl_cons, ih]; cases a <;> rfl

private theorem persists (m : Mark T) (h : History T) (as : List (Action T)) (hm : m ∈ h) :
    as.foldl Mark.advance m ∈ as.foldl record h := by
  induction as generalizing m h with
  | nil => exact hm
  | cons a as ih =>
    apply ih
    cases a with
    | mem e => exact List.mem_cons_of_mem _ hm
    | sync t op => exact List.mem_map.mpr ⟨m, hm, rfl⟩

private theorem origins (m : Mark T) (as : List (Action T)) (h : History T)
    (hm : m ∈ as.foldl record h) :
    (∃ n ∈ h, m = as.foldl Mark.advance n) ∨
    ∃ pre e rest, as = pre ++ .mem e :: rest ∧ m = rest.foldl Mark.advance (Mark.start e) := by
  induction as generalizing h with
  | nil => exact .inl ⟨m, hm, rfl⟩
  | cons a as ih =>
    rcases ih (record h a) hm with ⟨n, hn, eq⟩ | ⟨pre, e, rest, rfl, eq⟩
    · cases a with
      | mem e =>
        rcases List.mem_cons.mp hn with rfl | hn
        · exact .inr ⟨[], e, as, rfl, eq⟩
        · exact .inl ⟨n, hn, eq⟩
      | sync t op =>
        obtain ⟨n', hn', rfl⟩ := List.mem_map.mp hn
        exact .inl ⟨n', hn', eq⟩
    · exact .inr ⟨a :: pre, e, rest, rfl, eq⟩

theorem detects_iff (p : Policy) (as : List (Action T)) (f : XEvent T) :
    detects p (as.foldl record []) (.mem f) = true ↔
      ∃ pre e between, as = pre ++ .mem e :: between ∧
        conflicts p e f = true ∧ ¬ HB e between f := by
  simp only [detects, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨m, hm, hc, hu⟩
    rcases origins m as [] hm with ⟨n, hn, _⟩ | ⟨pre, e, rest, eq, rfl⟩
    · cases hn
    · refine ⟨pre, e, rest, eq, ?_, fun h => ?_⟩
      · simpa only [event_unchanged, Mark.start] using hc
      · rw [(seen_hb ..).mpr h] at hu
        cases hu
  · rintro ⟨pre, e, rest, rfl, hc, hu⟩
    refine ⟨rest.foldl Mark.advance (Mark.start e), ?_, ?_, ?_⟩
    · rw [List.foldl_append, List.foldl_cons]
      exact persists _ _ _ (List.mem_cons_self ..)
    · simpa only [event_unchanged, Mark.start] using hc
    · exact Bool.eq_false_iff.mpr (fun h => hu ((seen_hb ..).mp h))

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Proofs

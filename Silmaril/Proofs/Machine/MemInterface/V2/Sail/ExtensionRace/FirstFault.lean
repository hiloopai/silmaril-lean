module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Defs
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs

open Control V2.X86 Silmaril.X86.MemoryModel.Tso
open RaceUB (Action Policy clean detects record History)
open Cslib (LTS)

variable {A : Interface.{0, 0}} {T F Q E : Type}

-- Split at the specified occurrence, allowing private and environment ticks
-- up to the instant of the offer.
theorem take_offer {L : LTS Q (Tick T E)} {q q' : Q} {xs ys : List E} {e : E}
    (h : Visible.Runs L q (xs ++ e :: ys) q') :
    ∃ a t b, Visible.Runs L q xs a ∧ L.Tr a (.effect t e) b := by
  obtain ⟨zs, path, he⟩ := h
  induction path generalizing xs with
  | refl => simp [Visible.events] at he
  | @stepL x z v zs u step _ ih =>
    cases z with
    | effect t f =>
      cases xs with
      | nil =>
        have : f = e := (List.cons.inj he).1
        subst f
        exact ⟨x, t, v, ⟨[], .refl, rfl⟩, step⟩
      | cons y xs =>
        obtain ⟨rfl, eq⟩ := List.cons.inj he
        obtain ⟨a, w, b, ⟨ws, pre, ev⟩, next⟩ := ih eq
        exact ⟨a, w, b, ⟨_, .stepL step pre, congrArg (f :: ·) ev⟩, next⟩
    | silent _ | env =>
      obtain ⟨a, w, b, ⟨ws, pre, ev⟩, next⟩ := ih he
      exact ⟨a, w, b, ⟨_, .stepL step pre, ev⟩, next⟩

variable {M N : Profile A T F} {sync : Edges T F} {p : Policy}
    {P : Program (Extension.sum x86Interface A) T Q} {q q' : Q} {m u : Mem}
    {es : List (XEvent T ⊕ F)}

theorem actions_left (sync : Edges T F) (xs : List (XEvent T)) :
    actions sync (xs.map Sum.inl) = xs.map Action.mem := by
  induction xs with
  | nil => rfl
  | cons e xs ih => exact congrArg (Action.mem e :: ·) ih

variable [DecidableEq T]

private theorem first_bad (xs : List (XEvent T ⊕ F)) (h : History T)
    (bad : clean p h (actions sync xs) ≠ true) :
    ∃ pre e ys, xs = pre ++ Sum.inl e :: ys ∧ clean p h (actions sync pre) = true ∧
      detects p ((actions sync pre).foldl record h) (.mem e) = true := by
  induction xs generalizing h with
  | nil => exact (bad rfl).elim
  | cons x xs ih =>
    cases x with
    | inl e =>
      cases hd : detects p h (.mem e) with
      | true => exact ⟨[], e, xs, rfl, rfl, hd⟩
      | false =>
        change clean p h (.mem e :: actions sync xs) ≠ true at bad
        simp only [clean, hd, Bool.not_false, Bool.true_and] at bad
        obtain ⟨pre, f, ys, rfl, ok, hit⟩ := ih _ bad
        refine ⟨.inl e :: pre, f, ys, rfl, ?_, hit⟩
        change clean p h (.mem e :: actions sync pre) = true
        simp [clean, hd, ok]
    | inr f =>
      cases he : sync f with
      | none =>
        have eq (ys) : actions sync (.inr f :: ys) = actions sync ys := by
          simp [actions, he]
        rw [eq] at bad
        obtain ⟨pre, e, ys, rfl, ok, hit⟩ := ih _ bad
        exact ⟨.inr f :: pre, e, ys, rfl, by rw [eq]; exact ok, by rw [eq]; exact hit⟩
      | some x =>
        obtain ⟨t, op⟩ := x
        have eq (ys) : actions sync (.inr f :: ys) = .sync t op :: actions sync ys := by
          simp [actions, he]
        rw [eq] at bad
        obtain ⟨pre, e, ys, rfl, ok, hit⟩ := ih (record h (.sync t op)) bad
        exact ⟨.inr f :: pre, e, ys, rfl, by rw [eq]; exact ok, by rw [eq]; exact hit⟩

theorem clean_or_fault {s} (h : Visible.Runs (run M P) (q, M.initial m) es (q', s)) :
    clean p [] (actions sync es) = true ∨ Fault M sync p P q m := by
  by_cases ok : clean p [] (actions sync es) = true
  · exact .inl ok
  obtain ⟨pre, e, ys, rfl, safe, hit⟩ := first_bad es [] ok
  obtain ⟨⟨a, v⟩, t, ⟨b, w⟩, before, ⟨c, r, issue, step⟩, _⟩ := take_offer h
  cases c with
  | inr _ => exact step.elim
  | inl c =>
    obtain ⟨obs, ready⟩ := M.plain step
    exact .inr ⟨pre, a, v, t, c, r, e, b, before, ready, issue, obs, safe, hit⟩

theorem base_to_checked (h : Runs M P q q' m es u) : Checked M sync p P q q' m es u := by
  obtain ⟨s, path, done⟩ := h
  rcases clean_or_fault (sync := sync) (p := p) path with ok | bad
  · exact .inr ⟨ok, s, path, done⟩
  · exact .inl bad

theorem fault_mono (replay : Replay M N sync p P q m)
    (h : Fault M sync p P q m) : Fault N sync p P q m := by
  obtain ⟨pre, a, s, t, c, r, e, b, path, ready, issue, obs, ok, hit⟩ := h
  obtain ⟨v, path', gate, _⟩ := replay path ok
  exact ⟨pre, a, v, t, c, r, e, b, path', gate t ready, issue, obs, ok, hit⟩

theorem checked_mono (replay : Replay M N sync p P q m)
    (h : Checked M sync p P q q' m es u) : Checked N sync p P q q' m es u := by
  rcases h with bad | ⟨ok, s, path, done⟩
  · exact .inl (fault_mono replay bad)
  obtain ⟨v, path', _, finish⟩ := replay path ok
  exact .inr ⟨ok, v, path', finish u done⟩

theorem fault_writesOnly_to_conflict (h : Fault M sync .writesOnly P q m) :
    Fault M sync .conflict P q m := by
  obtain ⟨pre, a, s, t, c, r, e, b, path, ready, issue, obs, _, hit⟩ := h
  rcases clean_or_fault (sync := sync) (p := .conflict) path with ok | bad
  · refine ⟨pre, a, s, t, c, r, e, b, path, ready, issue, obs, ok, ?_⟩
    rw [RaceUB.detects_iff] at hit ⊢
    obtain ⟨xs, f, ys, eq, both, unordered⟩ := hit
    refine ⟨xs, f, ys, eq, ?_, unordered⟩
    simp only [RaceUB.conflicts, Policy.matches, Bool.and_eq_true, Bool.or_eq_true] at both ⊢
    exact ⟨.inl both.1.1, both.2⟩
  · exact bad

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs

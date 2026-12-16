module

public import Silmaril.Dwarf.Line.Ranges

public section

namespace Silmaril.Proofs.Dwarf.Line
open Silmaril.Dwarf.Line

theorem ok_bind {ε α β : Type} (m : Except ε α) (f : α → Except ε β) (v : β) :
    (m >>= f) = .ok v ↔ ∃ a, m = .ok a ∧ f a = .ok v := by
  cases m <;> simp [bind, Except.bind]

theorem fold_iff (h : Header) (a b : State) (ops : List Op) :
    ops.foldlM (step h) a = .ok b ↔ Executes h a ops b := by
  induction ops generalizing a with
  | nil =>
    constructor
    · intro e
      cases Except.ok.inj e
      exact .nil _
    · intro e
      cases e
      rfl
  | cons op ops ih =>
    rw [List.foldlM_cons, ok_bind]
    constructor
    · rintro ⟨mid, hm, he⟩
      exact .cons hm ((ih mid).mp he)
    · intro e
      cases e with
      | cons hm he => exact ⟨_, hm, (ih _).mpr he⟩

theorem run_iff (h : Header) (ops : List Op) (m : Matrix) :
    run h ops = .ok m ↔ Produces h ops m := by
  unfold run Produces
  cases h.valid <;> cases h.files.toList.all h.validFile <;>
    simp [ok_bind, fold_iff, throw]
  apply exists_congr
  intro s
  cases s.pending <;> simp

theorem consecutive_cons (e : Entry) (es : List Entry) (s : Span) :
    Consecutive (e :: es) s ↔
      (e = .row s.row ∧ ∃ next after, es = next :: after ∧ next.pc = s.limit) ∨
      Consecutive es s := by
  constructor
  · rintro ⟨_ | ⟨hd, tl⟩, next, after, eq, bound⟩
    · exact .inl ⟨(List.cons.inj eq).1, next, after, (List.cons.inj eq).2, bound⟩
    · exact .inr ⟨tl, next, after, (List.cons.inj eq).2, bound⟩
  · rintro (⟨rfl, next, after, rfl, bound⟩ | ⟨pre, next, after, rfl, bound⟩)
    · exact ⟨[], next, after, rfl, bound⟩
    · exact ⟨e :: pre, next, after, rfl, bound⟩

theorem mem_spans (es : List Entry) (s : Span) :
    s ∈ spans es ↔ Consecutive es s := by
  induction es with
  | nil => simp [spans, Consecutive]
  | cons e es ih =>
    rw [consecutive_cons, ← ih]
    cases e with
    | stop => simp [spans]
    | row r =>
      cases es <;> cases s <;> simp [spans, eq_comm]

theorem mem_events (es : List Entry) (p : PC) (r : Row) :
    r ∈ events es p ↔ .row r ∈ es ∧ r.regs.pc = p := by
  simp only [events, List.mem_filterMap]
  constructor
  · rintro ⟨_ | _, hm, eq⟩ <;> simp_all <;> grind
  · rintro ⟨hm, eq⟩
    exact ⟨.row r, hm, by simp [eq]⟩

theorem sameSources_iff (xs ys : List (Option Source)) :
    sameSources xs ys = true ↔ ∀ src, src ∈ xs ↔ src ∈ ys := by
  simp only [sameSources, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨ab, ba⟩ x => ⟨ab x, ba x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

theorem validate_iff (es : List Entry) (pcs : List PC) (expected : PC → List (Option Source)) :
    validate es pcs expected = true ↔ CorrectOn es (· ∈ pcs) (fun p x => x ∈ expected p) := by
  simp only [validate, List.all_eq_true, sameSources_iff, List.mem_map,
    List.mem_filter, decide_eq_true_eq, mem_spans, CorrectOn, Reports, and_assoc]

end Silmaril.Proofs.Dwarf.Line

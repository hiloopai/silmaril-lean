module

public import Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter.Defs

public section

namespace Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter

open Silmaril.Elgot (iter)

universe u
variable {E S R : Type u} {decode : E → Option S}
  {f : S → Finite (FreeMonoid E) (R ⊕ S)}

private theorem cut_done {s : S} {w : FreeMonoid E} (h : RoundWord decode s w) :
    cut decode w = (w, none) := by
  obtain ⟨head, tail, hw, hh, ht⟩ := h
  have hu : ∀ e ∈ tail, (decode e).isNone = true := by
    intro e he
    simp [ht e he]
  have take : tail.takeWhile (fun e => (decode e).isNone) = tail := by
    simpa using List.takeWhile_append_of_pos (l₂ := []) hu
  have drop : tail.dropWhile (fun e => (decode e).isNone) = [] := by
    simpa using List.dropWhile_append_of_pos (l₂ := []) hu
  simp only [cut, hw, take, drop, List.head?_nil, Option.bind_none]
  exact congrArg (fun v => (v, none)) (hw ▸ FreeMonoid.ofList_toList w)

private theorem run_starts
    (marked : ∀ s x w, (x, w) ∈ (f s).outcomes → RoundWord decode s w)
    {s : S} {r : R} {w : FreeMonoid E} (h : Runs f s r w) :
    ∃ head tail, w.toList = head :: tail ∧ decode head = some s := by
  cases h with
  | done h =>
    obtain ⟨head, tail, e, hm, _⟩ := marked _ _ _ h
    exact ⟨head, tail, e, hm⟩
  | @more _ _ _ u v h _ =>
    obtain ⟨head, tail, e, hm, _⟩ := marked _ _ _ h
    exact ⟨head, tail ++ v.toList, by rw [FreeMonoid.toList_mul, e]; rfl, hm⟩

private theorem cut_more {s next : S} {u v : FreeMonoid E} (hu : RoundWord decode s u)
    (hv : ∃ head tail, v.toList = head :: tail ∧ decode head = some next) :
    cut decode (u * v) = (u, some next) := by
  obtain ⟨head, tail, hword, hh, ht⟩ := hu
  obtain ⟨nextHead, rest, hv, hd⟩ := hv
  have all : ∀ e ∈ tail, (decode e).isNone = true := by
    intro e he
    simp [ht e he]
  have word : (u * v).toList = head :: (tail ++ v.toList) := by
    rw [FreeMonoid.toList_mul, hword]
    rfl
  simp only [cut, word, List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all,
    hv, List.takeWhile_cons, List.dropWhile_cons, hd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, List.head?_cons, Option.bind_some]
  exact congrArg (fun w => (w, some next)) (hword ▸ FreeMonoid.ofList_toList u)

theorem recover_iter_proof
    (marked : ∀ s x w, (x, w) ∈ (f s).outcomes → RoundWord decode s w)
    (finish : CanFinish f) (s : S) :
    recover decode (iter f s).outcomes = (f s).outcomes := by
  ext ⟨x, w⟩
  constructor
  · rintro ⟨r, log, h, eq⟩
    cases (mem_iter f s r log).1 h with
    | done h =>
      simp only [cut_done (marked _ _ _ h), Option.elim_none] at eq
      cases eq
      exact h
    | more edge tail =>
      simp only [cut_more (marked _ _ _ edge) (run_starts marked tail), Option.elim_some] at eq
      cases eq
      exact edge
  · intro h
    cases x with
    | inl r =>
      exact ⟨r, w, (mem_iter f s r w).2 (.done h), by
        rw [cut_done (marked _ _ _ h)]; rfl⟩
    | inr next =>
      obtain ⟨r, v, rv⟩ := finish next
      have tail := (mem_iter f next r v).1 rv
      exact ⟨r, w * v, (mem_iter f s r (w * v)).2 (.more h tail), by
        rw [cut_more (marked _ _ _ h) (run_starts marked tail)]; rfl⟩

end Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter

module

public import Silmaril.Formats.Cbor.Drisl.Events.Defs

public section

namespace Silmaril.Proofs.Formats.Cbor.Drisl.Events

open Silmaril.Formats Silmaril.Formats.Cbor.Drisl.Events

variable {N L : Type} {i : JsonIx}

theorem grammar_emit (t : Tree N L i) : Grammar i (arity t) (emit t) := by
  induction t <;> simp only [arity, emit] at * <;> constructor <;> assumption

theorem exists_of_grammar {n : Nat} {es : List (Event N L)} (h : Grammar i n es) :
    ∃ t : Tree N L i, arity t = n ∧ emit t = es := by
  induction h with
  | scalar leaf => exact ⟨.scalar leaf, rfl, rfl⟩
  | nil => exact ⟨.nil, rfl, rfl⟩
  | objNil => exact ⟨.objNil, rfl, rfl⟩
  | array _ ih =>
    obtain ⟨xs, rfl, rfl⟩ := ih
    exact ⟨.list xs, rfl, rfl⟩
  | map _ ih =>
    obtain ⟨xs, rfl, rfl⟩ := ih
    exact ⟨.map xs, rfl, rfl⟩
  | cons _ _ hv hxs =>
    obtain ⟨v, _, rfl⟩ := hv
    obtain ⟨xs, rfl, rfl⟩ := hxs
    exact ⟨.cons v xs, rfl, rfl⟩
  | objCons k _ _ hv hxs =>
    obtain ⟨v, _, rfl⟩ := hv
    obtain ⟨xs, rfl, rfl⟩ := hxs
    exact ⟨.objCons k v xs, rfl, rfl⟩

private def seed (s : Suffix N L) : JsonIx → Suffix N L
  | .val => s
  | .arr => .items .nil s
  | .obj => .fields .objNil s

private def result (s : Suffix N L) : {i : JsonIx} → Tree N L i → Option (Suffix N L)
  | .val, t => s.prepend t
  | .arr, t => some (.items t s)
  | .obj, t => some (.fields t s)

private theorem fold_emit (t : Tree N L i) (s : Suffix N L) :
    (emit t).foldrM Suffix.step (seed s i) = result s t := by
  induction t generalizing s <;> simp only [seed, result] at *
  all_goals simp [emit, List.foldrM_append, Suffix.step, *, Suffix.prepend]

theorem read_emit (t : Tree N L .val) : read? (emit t) = some t := by
  have h := fold_emit t .empty
  simp only [seed, result, Suffix.prepend] at h
  simp [read?, h]

/-- Reify a partially consumed suffix, including unmatched closing events. -/
private def describe : Suffix N L → List (Event N L)
  | .empty => []
  | .root v => emit v
  | .items xs s => emit xs ++ .endArray :: describe s
  | .fields xs s => emit xs ++ .endMap :: describe s
  | .pending v xs s => emit v ++ emit xs ++ .endMap :: describe s

private theorem describe_prepend {s s' : Suffix N L} {v : Tree N L .val}
    (h : s.prepend v = some s') : describe s' = emit v ++ describe s := by
  cases s <;> simp [Suffix.prepend] at h <;> subst s' <;> simp [describe, emit]

private theorem describe_step {s s' : Suffix N L} {e : Event N L}
    (h : Suffix.step e s = some s') : describe s' = e :: describe s := by
  cases e with
  | scalar leaf => simpa [emit] using describe_prepend h
  | endArray | endMap => cases Option.some.inj h; simp [describe, emit]
  | key k =>
    cases s <;> simp [Suffix.step] at h
    subst s'
    simp [describe, emit]
  | beginArray n | beginMap n =>
    cases s <;> simp [Suffix.step] at h
    obtain ⟨rfl, h⟩ := h
    simp [describe_prepend h, describe, emit]

private theorem describe_fold {es : List (Event N L)} {s : Suffix N L}
    (h : es.foldrM Suffix.step .empty = some s) : describe s = es := by
  induction es generalizing s with
  | nil => cases Option.some.inj h; rfl
  | cons e es ih =>
    rw [List.foldrM_cons] at h
    obtain ⟨_, tail, step⟩ := Option.bind_eq_some_iff.mp h
    rw [describe_step step, ih tail]

theorem emit_of_read {es : List (Event N L)} {t : Tree N L .val}
    (h : read? es = some t) : emit t = es := by
  unfold read? at h
  split at h
  · cases Option.some.inj h
    exact describe_fold (s := .root _) ‹_›
  · contradiction

end Silmaril.Proofs.Formats.Cbor.Drisl.Events

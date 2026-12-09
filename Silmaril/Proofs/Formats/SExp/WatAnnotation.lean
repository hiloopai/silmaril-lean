module

public import Silmaril.Formats.SExp.WatAnnotation.Defs

public section

/-! # Proofs: the current annotation frontend extends the frozen one -/

namespace Silmaril.Proofs.Formats.SExp.WatAnnotation

open Silmaril Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

theorem annotationBodyFuel?_of_v0 : ∀ (n : Nat) (cs : Chars) (b : AnnotationBody cs),
    annotationBodyFuelV0? n cs = some b → annotationBodyFuel? n cs = some b := by
  intro n
  induction n with
  | zero => intro cs b h; simp [annotationBodyFuelV0?] at h
  | succ fuel ih =>
    intro cs b h
    cases cs with
    | nil => simp [annotationBodyFuelV0?] at h
    | cons c r =>
      unfold annotationBodyFuelV0? at h
      unfold annotationBodyFuel?
      by_cases hc : c = ')'
      · simpa [hc] using h
      by_cases hs : IsSpaceChar c
      · simp only [hc, hs, dite_false, dite_true] at h ⊢
        cases ht : annotationBodyFuelV0? fuel r with
        | none => simp [ht] at h
        | some t =>
          rw [ih r t ht]
          simpa [ht] using h
      simp only [hc, hs, dite_false] at h ⊢
      by_cases hq : c = '"'
      · simp only [hq, dite_true] at h ⊢
        split at h
        · simp at h
        · next spelling bytes rest hp =>
          split
          · next hp' => rw [hp] at hp'; cases hp'
          · next spelling' bytes' rest' hp' =>
            rw [hp] at hp'
            cases hp'
            by_cases hl : bytes.length < 2 ^ 32 ∧ followAtomB .core3 true rest = true
            · simp only [hl, and_self, dite_true] at h ⊢
              cases ht : annotationBodyFuelV0? fuel rest with
              | none => simp [ht] at h
              | some t =>
                rw [ih rest t ht]
                simpa [ht] using h
            · simp [hl] at h
      simp only [hq, dite_false] at h ⊢
      by_cases hi : IsIdChar c
      · simp only [hi, dite_true] at h ⊢
        by_cases hf : followAtomB .core3 false (idRun r).2 = true
        · simp only [hf, dite_true] at h ⊢
          cases ht : annotationBodyFuelV0? fuel (idRun r).2 with
          | none => simp [ht] at h
          | some t =>
            rw [ih _ t ht]
            simpa [ht] using h
        · simp [hf] at h
      · simp [hi] at h

theorem annotationTail?_of_v0 (cs : Chars) (t : AnnotationTail cs)
    (h : annotationTailV0? cs = some t) : annotationTail? cs = some t := by
  unfold annotationTailV0? at h
  unfold annotationTail?
  split at h
  · next tail =>
    by_cases hid : (idRun tail).1 ≠ []
    · simp only [] at h ⊢
      cases hb : annotationBodyFuelV0? ((idRun tail).2.length + 1) (idRun tail).2 with
      | none => simp [hb] at h
      | some b =>
        rw [annotationBodyFuel?_of_v0 _ _ b hb]
        simpa [hb] using h
    · simp [hid] at h
  · simp at h

theorem lexGoFull_of_v0 (p : Profile) : ∀ (n : Nat) (cs : Chars) (ts : List Tok),
    lexGoFullV0 p n cs = some ts → lexGoFull p n cs = some ts := by
  intro n
  induction n with
  | zero => intro cs ts h; simp [lexGoFullV0] at h
  | succ n ih =>
    intro cs ts h
    cases cs with
    | nil => simpa [lexGoFullV0, lexGoFull] using h
    | cons c r =>
      have map {f : List Tok → List Tok} {cs : Chars} (h : f <$> lexGoFullV0 p n cs = some ts) :
          f <$> lexGoFull p n cs = some ts := by
        cases hv : lexGoFullV0 p n cs with
        | none => simp [hv] at h
        | some us => rw [ih _ _ hv]; simpa [hv] using h
      unfold lexGoFullV0 at h
      unfold lexGoFull
      split_ifs at h ⊢ <;> first
        | exact ih _ _ h
        | exact map h
        | (split at h <;> simp_all; done)
        | (split at h
           · simp at h
           · first
               | (rw [annotationTail?_of_v0 _ _ ‹annotationTailV0? r = some _›]
                  exact ih _ _ h)
               | (simp_all
                  obtain ⟨_, a, ha, rfl⟩ := h
                  exact ⟨a, ih _ _ ha, rfl⟩))

theorem sexpWatFullExec?_of_v0 {p : Profile} {s : String} {t : SExp}
    (h : sexpWatFullExecV0? p s = some t) : sexpWatFullExec? p s = some t := by
  unfold sexpWatFullExecV0? at h
  unfold sexpWatFullExec?
  cases hb : sexpWatByteExec? p s with
  | some t' => simpa [hb] using h
  | none =>
    simp only [hb] at h ⊢
    cases hl : lexGoFullV0 p (s.toList.length + 1) s.toList with
    | none => simp [hl] at h
    | some ts =>
      rw [lexGoFull_of_v0 p _ _ ts hl]
      simpa [hl] using h

end Silmaril.Proofs.Formats.SExp.WatAnnotation

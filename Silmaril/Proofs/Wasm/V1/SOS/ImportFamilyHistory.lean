module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
variable {k : Nat} {S : Type} {R : Replies k S}

theorem segment_trans {a b c : List (Fin k)} {p q r : Values} {s t u : S}
    (h₁ : Segment R a p s b q t) (h₂ : Segment R b q t c r u) : Segment R a p s c r u := by
  induction h₂ with
  | initial => exact h₁
  | values _ hr ih => exact .values ih hr

theorem segment_suffix {a b : List (Fin k)} {p q : Values} {s t : S}
    (h : Segment R a p s b q t) : b.IsSuffix a := by
  induction h with
  | initial => exact ⟨[], rfl⟩
  | @values i rest p q s t prior reply ih =>
    obtain ⟨xs, hx⟩ := ih
    exact ⟨xs ++ [i], by simpa only [List.append_assoc, List.singleton_append] using hx⟩

theorem segment_remaining_le {a b : List (Fin k)} {p q : Values} {s t : S}
    (h : Segment R a p s b q t) : b.length ≤ a.length := by
  obtain ⟨pre, he⟩ := segment_suffix h
  rw [← he, List.length_append]
  omega

/-- A store fold names the post-store; the proof builds actual policy edges.
Execution is derived separately using the native/Core continuation theorems. -/
theorem empty_segment (B : Fin k → S → S) (hr : ∀ i s, R i s (.values []) (B i s))
    (part remaining : List (Fin k)) (p : Values) (s : S) :
    Segment R (part ++ remaining) p s remaining p (part.foldl (fun s i => B i s) s) := by
  induction part generalizing s with
  | nil => exact .initial
  | cons i part ih =>
    have first : Segment R (i :: part ++ remaining) p s (part ++ remaining) p (B i s) := by
      simpa only [List.append_nil, List.cons_append] using (Segment.values Segment.initial (hr i s))
    exact segment_trans first (ih (B i s))
end Silmaril.Wasm.V1.SOS.ImportFamily.Proofs

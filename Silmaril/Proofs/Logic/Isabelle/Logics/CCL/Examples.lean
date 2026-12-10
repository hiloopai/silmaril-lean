module

public import Silmaril.Logic.Isabelle.Logics.CCL.Thms

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Examples

open Silmaril.Logic.Isabelle.Logics.CCL

/-- One unfolding produces one cell on the left and two on the right. -/
theorem streams {s t : Term} (h : Eval s (.pair .tt s)) (k : Eval t (.pair .tt (.pair .tt t))) :
    Equiv s t := by
  let R := fun x y : Term =>
    (x = .tt ∧ y = .tt) ∨ (x = s ∧ (y = t ∨ y = .pair .tt t))
  refine ⟨R, ?_, .inr ⟨rfl, .inl rfl⟩⟩
  intro x y e
  have bit : R .tt .tt := .inl ⟨rfl, rfl⟩
  have matchPair {u v} (f : Eval u (.pair .tt v)) (r : R s v) :
      Forward R s u ∧ Forward (Function.swap R) u s :=
    ⟨fun _ a => h.deterministic a ▸ ⟨_, f, bit, r⟩, fun _ a => f.deterministic a ▸ ⟨_, h, bit, r⟩⟩
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · constructor <;> intro v a <;> cases a <;> exact ⟨_, .bit true, rfl⟩
  · exact matchPair k (.inr ⟨rfl, .inr rfl⟩)
  · exact matchPair (.pair _ _) (.inr ⟨rfl, .inl rfl⟩)

/-- The two related stream tails and one Boolean row form a bisimulation. -/
theorem stream_rows {s t : Term} (h : Eval s (.pair .tt s)) (k : Eval t (.pair .tt (.pair .tt t))) :
    let rows := [Term.pair s t, .pair s (.pair .tt t), .pair .tt .tt]
    ∀ x ∈ rows, Progress true rows x := by
  intro rows x hx
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact .pair h k (by simp [rows]) (by simp [rows])
  · exact .pair h (.pair _ _) (by simp [rows]) (by simp [rows])
  · exact .bit (.bit true) (.bit true)

theorem regular_streams {s t : Term} (h : Eval s (.pair .tt s)) (k : Eval t (.pair .tt (.pair .tt t))) :
    Regular [s, t, .pair .tt t, .tt] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact .pair h (by simp) (by simp)
  · exact .pair k (by simp) (by simp)
  · exact .pair (.pair _ _) (by simp) (by simp)
  · exact .bit (.bit true)

theorem complement_not_fixed (A : Set Program) : A ≠ Aᶜ := by
  intro h
  have e := Set.ext_iff.mp h (cls .tt)
  exact (show ¬ (cls .tt ∈ A ↔ cls .tt ∉ A) by tauto) e

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Examples

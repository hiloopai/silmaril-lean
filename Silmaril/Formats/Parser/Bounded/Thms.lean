module

public import Silmaril.Formats.Parser.Bounded.Defs

@[expose] public section

namespace Silmaril.Formats.Parser.Bounded

open Silmaril.Formats.Parser

universe u v w

variable {S : Type u} {I : Type v} {A : Type w}

namespace Family

variable (F : Family S I A)

theorem refines_support {G : Family S I A} (h : F.Refines G) (i : I) :
    F.support i ≤ G.support i := by
  intro s a ha
  exact h i s a ha

theorem precise_support {i j : I} (h : F.Precise i j) :
    F.support i ≤ F.support j := by
  intro s a ha
  exact h s a ha

theorem stable_of_precise_deterministic
    {i j : I} (precise : F.Precise i j) (deterministic : ∀ s a b,
      F.run j s = .success a → F.run j s = .success b → a = b)
    {s : S} {a b : A}
    (hi : F.run i s = .success a) (hj : F.run j s = .success b) : a = b := by
  apply deterministic s a b
  · exact precise s a hi
  · exact hj

theorem reject_excludes_success {i : I} {s : S}
    (h : F.run i s = .rejected) : ¬ ∃ a, F.intended s a := by
  intro h'
  obtain ⟨a, ha⟩ := h'
  exact (F.rejects_sound h a) ha

end Family

/-! ## Exhaustive limits -/

namespace OrderedFamily

variable [Preorder I] (F : OrderedFamily S I A)

theorem support_le_intended :
    (⨆ i, F.toFamily.support i) ≤ FixedAST.of F.toFamily.intended := by
  intro s a h
  exact F.sound_iSup h

theorem exhaustive_iff_support_eq
    (exhaustive : ∀ s a, F.toFamily.intended s a →
      ∃ i, F.toFamily.run i s = .success a) :
    (⨆ i, F.toFamily.support i) = FixedAST.of F.toFamily.intended :=
  F.complete_iSup exhaustive

end OrderedFamily

end Silmaril.Formats.Parser.Bounded

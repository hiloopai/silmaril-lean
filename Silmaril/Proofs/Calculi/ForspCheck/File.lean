module

public import Silmaril.Calculi.ForspCheck.Checker
public import Silmaril.Calculi.ForspSyntax.Thms
public import Silmaril.Calculi.ForspTyped.Thms

/-! # Transport typed execution through the actual reference file loader -/

public section
namespace Silmaril.Calculi.ForspCheck.Proofs

open Forsp.Reference
open ForspTyped
open ForspSyntax (runFile runFile_of_readText Macros)

variable {text : String} {macros : Macros}

private theorem initial (c : CheckedFile text macros) :
    Related [] .nil ((), ()) (start c.body c.input).store := ⟨rfl, rfl⟩

theorem safe (c : CheckedFile text macros) : c.Safe := by
  have labelled := c.program.erases.label 1
  obtain ⟨out, quiet, agrees, unique⟩ := adequacy c.program.code labelled (initial c)
  obtain ⟨out', N, _, _, done, prefixes⟩ :=
    type_safety ⟨c.program.code, labelled⟩ ⟨_, initial c⟩
  cases (unique (.ok out')).mp ⟨N, done⟩
  refine ⟨out, N, quiet, agrees, ?_, ?_⟩
  · rw [runFile_of_readText c.source]
    exact congrArg Except.ok done
  · intro n
    rw [runFile_of_readText c.source]
    rcases prefixes n with finished | ⟨cfg, live, resume⟩
    · exact .inl (congrArg Except.ok finished)
    · exact .inr ⟨cfg, congrArg Except.ok live, resume⟩

theorem ground (c : CheckedFile text macros) (hg : c.program.shape.Ground)
    (y : c.program.shape.Meaning) :
    c.denote.2 = y ↔ ∃ n out, runFile n text macros = .ok (.done out) ∧
      c.program.shape.Rel y out.stack := by
  simp only [runFile_of_readText c.source, Except.ok.injEq]
  exact ground_iff c.program.code (c.program.erases.label 1) (initial c) hg y

theorem accepted {hints : Hints} {t : Shape} (h : fileShape text hints macros = .ok t) :
    ∃ c, checkFile text hints macros = .ok c ∧ c.program.shape = t ∧ c.Safe := by
  unfold fileShape at h
  cases hc : checkFile text hints macros <;> rw [hc] at h
  · cases h
  · exact ⟨_, rfl, Except.ok.inj h, safe _⟩

end Silmaril.Calculi.ForspCheck.Proofs

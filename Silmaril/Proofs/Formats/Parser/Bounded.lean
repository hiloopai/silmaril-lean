module

public import Silmaril.Formats.Parser.Bounded.Defs
public import Silmaril.Formats.Parser.Relation.Thms

public section

namespace Silmaril.Proofs.Formats.Parser.Bounded

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.Bounded

universe u v w

variable {S : Type u} {I : Type v} {A : Type w}

theorem iSup_support_eq_intended_iff (F : Family S I A) :
    (⨆ i, F.support i) = FixedAST.of F.intended ↔ F.Exhaustive := by
  have mem : ∀ s a, (⨆ i, F.support i).rel s a ↔ ∃ i, F.run i s = .success a :=
    fun s a => ParseAST.iSup_apply (fun i => Outcome.successRel (F.run i)) s a
  constructor
  · intro h s a ha
    rw [← mem, h]
    exact ha
  · intro h
    apply le_antisymm
    · intro s a ha
      obtain ⟨i, hi⟩ := (mem s a).mp ha
      exact F.sound i s a hi
    · intro s a ha
      exact (mem s a).mpr (h s a ha)

end Silmaril.Proofs.Formats.Parser.Bounded

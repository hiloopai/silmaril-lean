module

public import Silmaril.Logic.Isabelle.Logics.CCL.Observation.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Observation.Contexts

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

theorem embed_run (t c x y : Term) : t.embed.run c x y = t :=
  Proofs.Logic.Isabelle.Logics.CCL.Observation.embed_run t c x y

/-- Full abstraction of simulation for termination tests in the represented contexts. -/
theorem contextual_iff {s t : Term} : Below s t ↔ Contextual s t :=
  Proofs.Logic.Isabelle.Logics.CCL.Observation.contextual_iff

theorem contextual_eq_iff {s t : Term} :
    Equiv s t ↔ ∀ b : Body, ∀ c, Terminates (b.call c s) ↔ Terminates (b.call c t) := by
  rw [eq_iff, contextual_iff, contextual_iff]
  exact ⟨fun h b c => ⟨h.1 b c, h.2 b c⟩, fun h => ⟨fun b c => (h b c).mp, fun b c => (h b c).mpr⟩⟩

end Silmaril.Logic.Isabelle.Logics.CCL
